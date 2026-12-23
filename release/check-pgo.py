"""check-pgo.py COMMIT BUILD checks a prepared release against its training commit."""
import json
import re
import subprocess
import sys
from pathlib import Path


def git(*args):
    return subprocess.check_output(["git", "-C", Path(__file__).resolve().parents[1], *args], text=True)


commit, directory = sys.argv[1:]
build = Path(directory)
revision = git("rev-parse", "--verify", f"{commit}^{{commit}}").strip()
if json.loads((build / "metadata.json").read_text())["revision"] != revision:
    sys.exit("Prepared build is for another revision")
record = json.loads((build / "build.json").read_text())
# The publisher also handles older release lines and republishing immutable tags.
if not git("ls-tree", revision, "--", "leap/pgo"):
    if "pgo" in record:
        sys.exit("Unexpected profile in a build of a revision without PGO")
    print(f"Publishing {revision} without PGO (no profile in this revision)")
    sys.exit(0)

pgo = record.get("pgo")
if not pgo:
    sys.exit("Missing release profile record")
print(f"LLVM function hash mismatches: {pgo['hashMismatches']}", flush=True)
if pgo["hashMismatches"] != 0:
    sys.exit("Refresh the release profile with bench/pgo.sh")
sha, compiler, trained, host, *_ = git("show", f"{revision}:leap/pgo/training.txt").splitlines()
if not re.fullmatch(r"[0-9a-f]{40}", trained) or trained == revision or git("merge-base", trained, revision).strip() != trained:
    sys.exit("Release candidate must be a profile refresh on top of its training revision")
changes = set(git("diff", "--name-only", trained, revision).splitlines())
if changes - {"leap/pgo/leap.profdata.zst", "leap/pgo/training.txt"}:
    sys.exit("Release sources differ from the training revision. Refresh the profile with bench/pgo.sh.")
if (pgo["sha256"], pgo["revision"], pgo["host"]) != (sha, trained, host):
    sys.exit("Release build does not match the candidate's checked-in profile")
if record["target"] != host or record["rustc"]["version"] != compiler:
    sys.exit("Release target or compiler differs from the training build")
