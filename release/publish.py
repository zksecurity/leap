#!/usr/bin/env python3
"""release/publish.py VERSION OUT BUILD...: publish leap VERSION (0.15) for every maintained Lean version together
(POLICIES.md): the one this checkout of main builds, and each older one whose branch release/old-branches.txt lists.

BUILD is a directory release/build.sh made: of one platform (linux-x86_64, which every Lean version has, or
linux-aarch64), of its Lean version's one commit, which is on that version's line (main or lean-X.Y). The builds of Lean
X.Y.Z become the release TAG X.Y-VERSION. Nothing is public before all of it is ready:

1. Checked: exactly the maintained Lean versions have builds, their commits are on their lines, no TAG names another
   commit, and this checkout's CHANGELOG has a section of each TAG.
2. OUT/TAG is made: each platform's tarball leap-TAG-PLATFORM.tar.gz, whose directory and metadata.json now carry TAG;
   SHA256SUMS of the tarballs; each platform's metadata.json and build.json, linux-x86_64's under these names, another's as
   metadata-PLATFORM.json and build-PLATFORM.json. A tarball is the same bytes in every publication of the build under TAG.
3. Each TAG's GitHub Release is uploaded as a draft, at its commit, with OUT/TAG's files and its CHANGELOG section as notes.
4. The drafts are made public, one right after the other.
5. All the TAGs enter the lists of releases, release/tags.txt and release/versions.txt (release/index.sh), in one pull
   request through main's merge queue, whose events go to the T3 thread T3CODE_THREAD_ID names. install.sh and
   `leap update` read the lists: they offer VERSION for every Lean version at once.

Run again after a failure it goes on: a public TAG's files never change, and are checked to be the same; a draft is made
again. The releases' binary caches are built apart, per package (release/cache-package.sh)."""
from __future__ import annotations

from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

REPO = "zksecurity/leap"
HERE = Path(__file__).resolve().parent
PLATFORMS = ("linux-x86_64", "linux-aarch64")
POLL = 60.0  # seconds between two looks at the lists' pull request


class Refused(Exception):
    """The publication stops; its text says why."""


def run(*command: str | Path) -> str:
    return subprocess.run([str(c) for c in command], check=True, stdout=subprocess.PIPE, text=True).stdout.strip()


def git(*args: str) -> str:
    return run("git", "-C", HERE, *args)


@dataclass
class Release:
    """One Lean version's release: its TAG, commit, line and the build directory of each platform."""
    tag: str
    lean: str
    line: str
    revision: str
    builds: dict[str, Path] = field(default_factory=dict)

    def suffix(self, platform: str) -> str:
        return "" if platform == "linux-x86_64" else f"-{platform}"

    def tarballs(self) -> list[str]:
        return [f"leap-{self.tag}-{p}.tar.gz" for p in self.builds]

    def records(self) -> list[str]:
        """The files beside the tarballs, which a published release is compared by."""
        return ["SHA256SUMS", *(f"{kind}{self.suffix(p)}.json" for p in self.builds for kind in ("metadata", "build"))]


def lines() -> dict[str, str]:
    """The maintained Lean versions, X.Y to the branch that builds it."""
    current = (HERE.parent / "leap/lean-meta/lean-toolchain").read_text().strip()
    m = re.fullmatch(r"leanprover/lean4:v(\d+\.\d+)\.\d+(-rc\d+)?", current)
    if not m:
        raise Refused(f"main's lean-toolchain is {current!r}")
    old = (HERE / "old-branches.txt").read_text().split()
    for branch in old:
        if not re.fullmatch(r"lean-\d+\.\d+", branch):
            raise Refused(f"old-branches.txt names {branch!r}")
    return {m[1]: "main", **{b.removeprefix("lean-"): b for b in old}}


def grouped(version: str, builds: list[Path]) -> list[Release]:
    """The releases BUILDS make, one of each maintained Lean version."""
    maintained, releases = lines(), dict[str, Release]()
    for build in builds:
        meta = json.loads((build / "metadata.json").read_text())
        lean, platform, revision = meta["toolchain"].removeprefix("leanprover/lean4:v"), meta["platform"], meta["revision"]
        minor = ".".join(lean.split(".")[:2])
        if not re.fullmatch(r"\d+\.\d+\.\d+(-rc\d+)?", lean) or minor not in maintained:
            raise Refused(f"{build} is of Lean {lean}, which leap does not maintain ({', '.join(maintained)})")
        if platform not in PLATFORMS:
            raise Refused(f"{build} is of another platform: {platform}")
        release = releases.setdefault(minor, Release(f"{minor}-{version}", lean, maintained[minor], revision))
        if (release.lean, release.revision) != (lean, revision):
            raise Refused(f"the builds of Lean {minor} are of {release.revision} (Lean {release.lean}) and {revision} (Lean {lean})")
        if platform in release.builds:
            raise Refused(f"two builds of Lean {minor} for {platform}")
        release.builds[platform] = build
    for minor in maintained:
        if minor not in releases or "linux-x86_64" not in releases[minor].builds:
            raise Refused(f"leap {version} has no linux-x86_64 build for Lean {minor}: a version is published for every maintained Lean version together")
    # The platforms in one order, the current Lean version last: its release becomes the latest one.
    ordered = [releases[minor] for minor in reversed(maintained)]
    for release in ordered:
        release.builds = {p: release.builds[p] for p in PLATFORMS if p in release.builds}
    return ordered


def notes(release: Release) -> str:
    """The release's notes: this checkout's CHANGELOG section of its TAG, and how to install it."""
    section = re.search(rf"^## {re.escape(release.tag)}\n(.*?)(?=^## |\Z)", (HERE.parent / "CHANGELOG.md").read_text(), re.M | re.S)
    if not section or not section[1].strip():
        raise Refused(f"CHANGELOG.md has no section {release.tag}")
    return (f"{section[1].strip()}\n\nLeap for Lean {release.lean}. Install it with\n\n```sh\n"
            f"curl -fsSL https://raw.githubusercontent.com/{REPO}/main/install.sh | sh -s -- {release.tag}\n```\n")


def check(release: Release) -> None:
    """RELEASE's commit is on its line, and its TAG, if there is one, names it."""
    if subprocess.run(["git", "-C", str(HERE), "merge-base", "--is-ancestor", release.revision, f"origin/{release.line}"]).returncode:
        raise Refused(f"{release.revision} is not on origin/{release.line}")
    refs = git("ls-remote", "origin", f"refs/tags/{release.tag}^{{}}", f"refs/tags/{release.tag}").splitlines()
    if refs and (tagged := refs[-1].split()[0]) != release.revision:
        raise Refused(f"{release.tag} names {tagged}, not {release.revision}")
    notes(release)
    for build in release.builds.values():
        subprocess.run(["sha256sum", "-c", "--quiet", "SHA256SUMS"], cwd=build, check=True)


def make(release: Release, out: Path) -> None:
    """RELEASE's files, in OUT."""
    out.mkdir(parents=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        for platform, build in release.builds.items():
            source, name = f"leap-{release.revision[:10]}-{platform}", f"leap-{release.tag}-{platform}"
            run("tar", "-C", tmp, "-xzf", build / f"{source}.tar.gz")
            (Path(tmp) / source).rename(Path(tmp) / name)
            metadata = Path(tmp) / name / "metadata.json"
            metadata.write_text(json.dumps({"tag": release.tag, **json.loads(metadata.read_text())}, indent=1) + "\n")
            # Its entries sorted, owned by root, at the commit's time (the build's SOURCE_DATE_EPOCH), and gzip's header without one.
            epoch = json.loads((build / "build.json").read_text())["environment"]["SOURCE_DATE_EPOCH"]
            with open(out / f"{name}.tar.gz", "wb") as f:
                tar = subprocess.Popen(["tar", "-C", tmp, "--sort=name", f"--mtime=@{epoch}", "--owner=0", "--group=0",
                                        "--numeric-owner", "-cf", "-", name], stdout=subprocess.PIPE)
                subprocess.run(["gzip", "-n"], stdin=tar.stdout, stdout=f, check=True)
                if tar.wait():
                    raise Refused(f"packing {name} failed")
            suffix = release.suffix(platform)
            shutil.copy(metadata, out / f"metadata{suffix}.json")
            shutil.copy(build / "build.json", out / f"build{suffix}.json")
            shutil.rmtree(Path(tmp) / name)
    (out / "SHA256SUMS").write_text(subprocess.run(["sha256sum", *release.tarballs()], cwd=out, check=True,
                                                   stdout=subprocess.PIPE, text=True).stdout)


def state(tag: str) -> str:
    """TAG's GitHub Release: `none`, `draft` or `public`."""
    releases = json.loads(run("gh", "release", "list", "-R", REPO, "--limit", "100", "--json", "tagName,isDraft"))
    return next(("draft" if r["isDraft"] else "public" for r in releases if r["tagName"] == tag), "none")


def upload(release: Release, out: Path) -> bool:
    """RELEASE's draft with OUT's files, made afresh; false when it is public already, with the same files."""
    match state(release.tag):
        case "public":
            with tempfile.TemporaryDirectory() as tmp:
                run("gh", "release", "download", release.tag, "-R", REPO, "-D", tmp, "-p", "SHA256SUMS", "-p", "*.json")
                for name in release.records():
                    if not (Path(tmp) / name).is_file() or (Path(tmp) / name).read_bytes() != (out / name).read_bytes():
                        raise Refused(f"{release.tag} is published with another {name}")
            assets = [a["name"] for a in json.loads(run("gh", "release", "view", release.tag, "-R", REPO, "--json", "assets"))["assets"]]
            if missing := set(release.tarballs()) - set(assets):
                raise Refused(f"{release.tag} is published without {', '.join(sorted(missing))}")
            return False
        case "draft":
            run("gh", "release", "delete", release.tag, "-R", REPO, "--yes")
    with tempfile.NamedTemporaryFile("w", suffix=".md") as f:
        f.write(notes(release))
        f.flush()
        run("gh", "release", "create", release.tag, "-R", REPO, "--draft", "--target", release.revision, "--title", f"leap {release.tag}",
            "--notes-file", f.name, *(out / name for name in (*release.tarballs(), *release.records())))
    return True


def pull_request(number: str) -> dict[str, object]:
    query = ('query($n: Int!) { repository(owner: "zksecurity", name: "leap") { pullRequest(number: $n) { '
             'merged state isInMergeQueue autoMergeRequest { enabledAt } } } }')
    found: dict[str, object] = json.loads(run("gh", "api", "graphql", "-F", f"n={number}", "-f", f"query={query}"))["data"]["repository"]["pullRequest"]
    return found


def queued(pr: dict[str, object]) -> bool:
    return bool(pr["isInMergeQueue"]) or pr["autoMergeRequest"] is not None


def enlist(version: str, releases: list[Release]) -> None:
    """The lists of releases with every TAG, landed on main as one pull request. A run again after a failure goes on with
    the branch release-lists-VERSION and its open pull request."""
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copy(HERE / "tags.txt", tmp)
        for release in releases:
            run("bash", HERE / "index.sh", tmp, release.tag, release.lean)
        for name in ("tags.txt", "versions.txt"):
            shutil.copy(Path(tmp) / name, HERE / name)
    if not git("status", "--porcelain", "--", "tags.txt", "versions.txt"):
        return
    branch, title = f"release-lists-{version}", f"release: leap {version} in the lists of releases"
    git("commit", "-q", "-m", title, "--", "tags.txt", "versions.txt")
    # The branch of a run before keeps its commits as parents, not its lists: these, made from the current main, replace them.
    if git("ls-remote", "--heads", "origin", branch):
        git("fetch", "-q", "origin", f"refs/heads/{branch}")
        git("merge", "-q", "-s", "ours", "--no-edit", "FETCH_HEAD")
    git("push", "-q", "origin", f"HEAD:refs/heads/{branch}")
    number = run("gh", "pr", "list", "-R", REPO, "--head", branch, "--base", "main", "--state", "open", "--json", "number", "-q", ".[0].number")
    if not number:
        number = run("gh", "pr", "create", "-R", REPO, "--base", "main", "--head", branch, "--title", title, "--body",
                     f"The lists of releases with {' and '.join(r.tag for r in releases)}.\n\nThread: {os.environ['T3CODE_THREAD_ID']}").rsplit("/", 1)[-1]
    if not queued(pull_request(number)):
        run("gh", "pr", "merge", number, "-R", REPO, "--auto", "--merge")
    print(f"release/publish.py: waiting for pull request #{number} to merge the lists of releases", file=sys.stderr, flush=True)
    while not (pr := pull_request(number))["merged"]:
        if pr["state"] != "OPEN" or not queued(pr):
            raise Refused(f"pull request #{number} of the lists of releases left the merge queue unmerged")
        time.sleep(POLL)


def main(args: list[str]) -> int:
    if len(args) < 3 or not re.fullmatch(r"\d+\.\d+", args[0]):
        print("usage: release/publish.py VERSION OUT BUILD...", file=sys.stderr)
        return 2
    version, out = args[0], Path(args[1]).resolve()
    try:
        if "T3CODE_THREAD_ID" not in os.environ:
            raise Refused("T3CODE_THREAD_ID names the thread the lists' pull request reports to")
        releases = grouped(version, [Path(b).resolve() for b in args[2:]])
        git("fetch", "-q", "origin", *(f"refs/heads/{r.line}:refs/remotes/origin/{r.line}" for r in releases))
        for release in releases:
            if (out / release.tag).exists():
                raise Refused(f"{out / release.tag} exists")
            check(release)
        try:
            for release in releases:
                make(release, out / release.tag)
            drafts = [release for release in releases if upload(release, out / release.tag)]
            for release in drafts:
                run("gh", "release", "edit", release.tag, "-R", REPO, "--draft=false", f"--latest={str(release.line == 'main').lower()}")
            enlist(version, releases)
        except BaseException:
            # A publication that fails leaves no OUT/TAG: run again, it makes them again, the same bytes.
            for release in releases:
                shutil.rmtree(out / release.tag, ignore_errors=True)
            raise
    except (Refused, subprocess.CalledProcessError) as e:
        print(f"release/publish.py: {e}", file=sys.stderr)
        return 1
    print(f"release/publish.py: {' and '.join(r.tag for r in releases)} published")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
