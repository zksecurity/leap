#!/usr/bin/env python3
"""release/aarch64/packages.py: the packages the binary cache of this checkout's Lean version holds, as a JSON array of the
builds that make them: {"id": ID, "script": release/ script, "args": its arguments between TAG and OUT}. The packages of
release/cached-packages.txt (cache-package.sh), whose ID is the name, and the git packages each one's own manifest pins at
its tag (cache-dependency.sh), one build for each package at a revision, whose ID is NAME-REV."""
import json
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def git(directory: str, *args: str) -> str:
    return subprocess.run(["git", "-C", directory, *args], check=True, capture_output=True, text=True).stdout


def manifest(url: str, ref: str) -> str:
    """The text of the manifest of the git repository URL at REF, empty when it has none."""
    with tempfile.TemporaryDirectory() as checkout:
        git(checkout, "init", "-q")
        git(checkout, "fetch", "-q", "--depth=1", url, ref)
        if not git(checkout, "ls-tree", "FETCH_HEAD", "lake-manifest.json"):
            return ""
        return git(checkout, "show", "FETCH_HEAD:lake-manifest.json")


def dependencies(text: str) -> list[dict[str, str]]:
    """The builds of the git packages that a manifest's TEXT pins."""
    packages = json.loads(text)["packages"] if text else []
    return [{"id": f"{p['name']}-{p['rev']}", "script": "cache-dependency.sh",
             "args": " ".join([p["name"], p["url"], p["rev"], p.get("subDir") or "."])}
            for p in packages if p["type"] == "git"]


def main() -> None:
    lean = (ROOT / "leap/lean-meta/lean-toolchain").read_text().strip().removeprefix("leanprover/lean4:")
    builds: list[dict[str, str]] = []
    for line in (ROOT / "release/cached-packages.txt").read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        name, url = line.split()[:2]
        builds.append({"id": name, "script": "cache-package.sh", "args": name})
        builds += [d for d in dependencies(manifest(url, f"refs/tags/{lean}")) if d not in builds]
    print(json.dumps(builds))


if __name__ == "__main__":
    main()
