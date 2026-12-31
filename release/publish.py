#!/usr/bin/env python3
"""release/publish.py VERSION OUT BUILD...: publish leap VERSION (0.15) for every maintained Lean version together
(POLICIES.md), as origin/main has them: the one main builds, and each older one whose branch release/old-branches.txt
lists. It runs in a checkout of main as it is on origin.

BUILD is a directory release/build.sh made: of one platform (linux-x86_64, which every Lean version has, linux-aarch64,
or darwin-aarch64), of its Lean version's one commit, which is on that version's line (main or lean-X.Y). The builds of Lean
X.Y.Z become the release TAG X.Y-VERSION. Nothing is public before all of it is ready:

1. Checked: this checkout's release scripts, lists and CHANGELOG are origin/main's; exactly the maintained Lean versions
   have builds, each of a commit that is on the version's line and pins it, by the records inside its tarball; no TAG
   names another commit; the CHANGELOG has a section whose heading lists each TAG; and the lists of releases (step 5) can be made.
2. Each TAG's files are made: each platform's tarball leap-TAG-PLATFORM.tar.zst, whose directory and metadata.json now carry TAG;
   leap-unpack-TAG-PLATFORM, leap-TAG-PLATFORM.debug and leap-kit-TAG-PATCH-PLATFORM.tar.zst per patch,
   leap-kit-sources-TAG-PLATFORM.tar, the source of the kits' GNU libraries (kit_sources.py, which refuses a kit of others), with SHA256SUMS for each platform; each platform's metadata.json and build.json, linux-x86_64's under these names, another's as
   metadata-PLATFORM.json and build-PLATFORM.json. A tarball is the same bytes in every publication of the build under TAG.
3. Each TAG's GitHub Release is uploaded as a draft, at its commit, with its files and its CHANGELOG section as notes.
4. The drafts are made public, one right after the other. When one cannot be, those of this run become drafts again.
5. All the TAGs enter the lists of releases, release/tags.txt and release/versions.txt (release/index.sh), in one pull
   request through main's merge queue, whose events go to the T3 thread T3CODE_THREAD_ID names. install.sh and
   `leap update` read the lists: they offer VERSION for every Lean version at once. This is what publishes VERSION: GitHub
   has no step that makes two releases public at once.
6. The files are left in OUT/TAG, and the originals of the kits' sources, by SHA-256, in OUT/.kit-sources.

Run again after a failure, or after it was killed, it goes on: a public TAG's files never change, and are checked to be
the same, by the SHA-256 GitHub records; a draft is made again. Run again with the builds of a platform that the public TAGs
lack, linux-aarch64's when they came later, beside the same others, it adds that platform's files to them and their checksums to SHA256SUMS. One run at a time works in OUT. The releases' binary caches are built apart, per package (release/cache-package.sh)."""
from __future__ import annotations

from dataclasses import dataclass, field
import fcntl
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
import time

import kit_sources
import licenses

REPO = "zksecurity/leap"
HERE = Path(__file__).resolve().parent
PLATFORMS = ("linux-x86_64", "linux-aarch64", "darwin-aarch64")
INPUTS = ("release", "CHANGELOG.md", "leap/lean-meta/lean-toolchain", "leap/lean-meta/lean-patches.tsv")  # what of the checkout a publication reads
POLL = 60.0  # seconds between two looks at the lists' pull request


class Refused(Exception):
    """The publication stops; its text says why."""


def run(*command: str | Path) -> str:
    return subprocess.run([str(c) for c in command], check=True, stdout=subprocess.PIPE, text=True).stdout.strip()


def git(*args: str) -> str:
    return run("git", "-C", HERE, *args)


@dataclass
class Release:
    """One Lean version line's release: its TAG, base Lean version, supported patches, commit, line and platform builds."""
    tag: str
    lean: str
    patches: list[str]
    line: str
    revision: str
    builds: dict[str, Path] = field(default_factory=dict)

    def suffix(self, platform: str) -> str:
        return "" if platform == "linux-x86_64" else f"-{platform}"

    def kits(self, name: str, platform: str) -> list[str]:
        return [f"leap-kit-{name}-{patch}-{platform}.tar.zst" for patch in self.patches]

    def sources(self, platform: str) -> str:
        return f"leap-kit-sources-{self.tag}-{platform}.tar"

    def downloads(self, platform: str) -> list[str]:
        """In the order they are added to a public release: a kit is never there without its source."""
        name = f"{self.tag}-{platform}"
        return [f"leap-{name}.tar.zst", f"leap-unpack-{name}", f"leap-{name}.debug", self.sources(platform), *self.kits(self.tag, platform)]

    def files(self, platform: str) -> list[str]:
        return [*(f"{kind}{self.suffix(platform)}.json" for kind in ("metadata", "build")), *self.downloads(platform)]


def sha256(path: Path) -> str:
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def lines() -> dict[str, str]:
    """The maintained Lean versions, X.Y to the branch that builds it, of origin/main just fetched."""
    git("fetch", "-q", "origin", "refs/heads/main:refs/remotes/origin/main")
    if differs := run("git", "-C", HERE.parent, "diff", "--name-only", "origin/main", "--",
                      *(p for p in INPUTS if (HERE.parent / p).exists() or subprocess.run(["git", "-C", str(HERE.parent), "cat-file", "-e", f"origin/main:{p}"], stderr=subprocess.DEVNULL).returncode == 0)):
        raise Refused(f"this checkout is not origin/main's in {', '.join(differs.splitlines())}")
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
        patches = list(meta.get("patches") or [lean])
        minor = ".".join(lean.split(".")[:2])
        if not re.fullmatch(r"\d+\.\d+\.\d+(-rc\d+)?", lean) or minor not in maintained:
            raise Refused(f"{build} is of Lean {lean}, which leap does not maintain ({', '.join(maintained)})")
        if platform not in PLATFORMS:
            raise Refused(f"{build} is of another platform: {platform}")
        release = releases.setdefault(minor, Release(f"{minor}-{version}", lean, patches, maintained[minor], revision))
        if (release.lean, release.patches, release.revision) != (lean, patches, revision):
            raise Refused(f"the builds of Lean {minor} are of {release.revision} (Lean {release.lean}, patches {release.patches}) and {revision} (Lean {lean}, patches {patches})")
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
    """The release's notes: this checkout's CHANGELOG section whose heading lists its TAG, and how to install it."""
    section = re.search(rf"^## (?:[^\n]*, )?{re.escape(release.tag)}(?:, [^\n]*)?\n(.*?)(?=^## |\Z)", (HERE.parent / "CHANGELOG.md").read_text(), re.M | re.S)
    if not section or not section[1].strip():
        raise Refused(f"CHANGELOG.md has no section {release.tag}")
    lean_label = ", ".join(release.patches)
    return (f"{section[1].strip()}\n\nLeap for Lean {lean_label}. Install it with\n\n```sh\n"
            f"curl -fsSL https://raw.githubusercontent.com/{REPO}/main/install.sh | sh -s -- {release.tag}\n```\n")


def commit_patches(revision: str, base: str) -> list[str]:
    """The Lean patches COMMIT lists in leap/lean-meta/lean-patches.tsv, or [BASE] when that file is absent."""
    res = subprocess.run(["git", "-C", str(HERE), "show", f"{revision}:leap/lean-meta/lean-patches.tsv"],
                         capture_output=True, text=True)
    if res.returncode != 0:
        return [base]
    return [line.split("\t")[0].strip() for line in res.stdout.splitlines()
            if line.strip() and not line.lstrip().startswith("#")]


def check(release: Release) -> None:
    """RELEASE's commit is on its line and pins its Lean version, its TAG, if there is one, names it, and each build is what
    its records say: a platform's build of that commit, by the tarball's own metadata and binaries too. The x86-64 build used the
    profile its commit has, trained on the same sources (check-pgo.py)."""
    if subprocess.run(["git", "-C", str(HERE), "merge-base", "--is-ancestor", release.revision, f"origin/{release.line}"]).returncode:
        raise Refused(f"{release.revision} is not on origin/{release.line}")
    if (pinned := git("show", f"{release.revision}:leap/lean-meta/lean-toolchain")) != f"leanprover/lean4:v{release.lean}":
        raise Refused(f"{release.revision} builds {pinned}, not Lean {release.lean}")
    expected_patches = commit_patches(release.revision, release.lean)
    if release.patches != expected_patches:
        raise Refused(f"{release.revision} lists patches {expected_patches}, not {release.patches}")
    refs = git("ls-remote", "origin", f"refs/tags/{release.tag}^{{}}", f"refs/tags/{release.tag}").splitlines()
    if refs and (tagged := refs[-1].split()[0]) != release.revision:
        raise Refused(f"{release.tag} names {tagged}, not {release.revision}")
    notes(release)
    for platform, build in release.builds.items():
        name = f"leap-{release.revision[:10]}-{platform}"
        archive, debug = build / f"{name}.tar.gz", build / f"{name}.debug"
        if not debug.is_file():
            raise Refused(f"{build} lacks {debug.name}")
        digest = sha256(debug)
        names = release.kits(release.revision[:10], platform)
        paths = [archive, debug, *(build / kit for kit in names)]
        if (build / "SHA256SUMS").read_text() != "".join(f"{sha256(path)}  {path.name}\n" for path in paths):
            raise Refused(f"{build}'s SHA256SUMS is not of its {archive.name}, {debug.name} and compiler kits")
        kits = json.loads((build / "metadata.json").read_text()).get("executableKits", {})
        if set(kits) != set(release.patches):
            raise Refused(f"{build}'s compiler kits do not match {release.patches}")
        listed = git("ls-tree", "-r", "--full-tree", "--name-only", release.revision).splitlines()

        def digests(texts: dict[str, str]) -> dict[str, str]:
            """The SHA-256 by place of TEXTS, files of the release's commit."""
            return {place: hashlib.sha256(subprocess.run(["git", "-C", str(HERE), "cat-file", "blob", f"{release.revision}:{f}"], stdout=subprocess.PIPE,
                                                         check=True).stdout).hexdigest() for place, f in texts.items()}
        for patch, kit in zip(release.patches, names, strict=True):
            if (
                sha256(build / kit) != kits[patch].get("sha256")
                or not re.fullmatch("[0-9a-f]{64}", kits[patch].get("abi", ""))
                or not re.fullmatch("[0-9a-f]{64}", kits[patch].get("loaders", ""))
            ):
                raise Refused(f"{build}'s metadata.json does not match {kit}")
            if lacks := licenses.kit_wrong(build / kit, digests(licenses.kit_pinned(listed))):
                raise Refused(f"{build / kit} lacks license texts, or has others than its commit: {', '.join(lacks)}")
            if others := kit_sources.wrong(build / kit, platform, patch):
                raise Refused(f"{build / kit} has GNU libraries whose source release/kit-sources does not have: {', '.join(others)}")
        kit_sources.rows(platform, release.patches)
        with tarfile.open(archive) as tar:
            inside = tar.extractfile(f"{name}/metadata.json")
            if inside is None or json.loads(inside.read()) != json.loads((build / "metadata.json").read_text()):
                raise Refused(f"{build}'s metadata.json is not its tarball's")
            record = json.loads((build / "build.json").read_text())
            recorded = record["binaries"]
            for binary in ("leap-elab", "leap-launch", "leap-unpack"):
                member = tar.getmember(f"{name}/bin/{binary}")
                if not member.isfile() or not member.mode & 0o100:
                    raise Refused(f"{build}'s {binary} is not a regular executable")
                packed = tar.extractfile(member)
                if packed is None or hashlib.sha256(packed.read()).hexdigest() != recorded.get(binary, {}).get("sha256"):
                    raise Refused(f"{build}'s build.json is not of its tarball's {binary}")
            if lacks := licenses.wrong(tar, name, record.get("licenses", {}), digests(licenses.pinned(listed))):
                raise Refused(f"{archive} lacks license texts, or has others than its build's record and commit: {', '.join(lacks)}")
        info = record.get("debug", {})
        if (info.get("sha256") != digest or info.get("size") != debug.stat().st_size or
                not info.get("buildId") or info["buildId"] != recorded["leap-elab"].get("buildId")):
            raise Refused(f"{build}'s build.json does not match {debug.name} to leap-elab")
    profile = subprocess.run([sys.executable, "-B", str(HERE / "check-pgo.py"), release.revision, str(release.builds["linux-x86_64"])],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if profile.returncode:
        raise Refused(f"the profile of {release.builds['linux-x86_64']}: {profile.stdout.strip()}")


def _link_or_copy(src: Path, dst: Path) -> None:
    try:
        os.link(src, dst)
    except OSError:
        shutil.copyfile(src, dst)


def published_assets(tag: str) -> dict[str, str]:
    """The uploaded assets of the public release TAG, by name to GitHub's recorded digest."""
    found = json.loads(run("gh", "api", f"repos/{REPO}/releases/tags/{tag}"))["assets"]
    assets = {a["name"]: a["digest"] for a in found if a["state"] == "uploaded"}
    if unknown := sorted(name for name, digest in assets.items() if not digest):
        raise Refused(f"{tag} is published with {', '.join(unknown)}, of which GitHub records no digest")
    return assets


def published_whole_platforms(release: Release, assets: dict[str, str]) -> list[str]:
    """The platforms already listed whole in the public release's SHA256SUMS, using GitHub's recorded digests."""
    listed = assets.get("SHA256SUMS")
    if listed is None:
        return []
    platforms = list(release.builds)
    for mask in itertools.product((False, True), repeat=len(platforms) - 1):
        ps = [platforms[0], *(p for p, keep in zip(platforms[1:], mask, strict=True) if keep)]
        if not all(n in assets and assets[n].startswith("sha256:") for p in ps for n in release.downloads(p)):
            continue
        text = "".join(f"{assets[n].removeprefix('sha256:')}  {n}\n" for p in ps for n in release.downloads(p))
        if f"sha256:{hashlib.sha256(text.encode()).hexdigest()}" == listed:
            return ps
    return []


def make(release: Release, out: Path, kept: Path | None = None, published: dict[str, str] | None = None) -> None:
    """RELEASE's files, in OUT. For a platform already public on GitHub, reuse its published files from KEPT
    (or download its kit-sources archive when KEPT lacks it and GitHub's SHA256SUMS pins it) after checking
    the build's records and GitHub's SHA-256 digests, so later edits to kit-sources tables never change an
    already-public platform's files."""
    out.mkdir()
    whole_published = published_whole_platforms(release, published) if published is not None else []
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        for platform, build in release.builds.items():
            source, name = f"leap-{release.revision[:10]}-{platform}", f"leap-{release.tag}-{platform}"
            suffix = release.suffix(platform)
            record = json.loads((build / "build.json").read_text())
            epoch = record["environment"]["SOURCE_DATE_EPOCH"]
            tagged_meta = json.dumps({"tag": release.tag, **json.loads((build / "metadata.json").read_text())}, indent=1) + "\n"
            (out / f"metadata{suffix}.json").write_text(tagged_meta)
            shutil.copy(build / "build.json", out / f"build{suffix}.json")
            shutil.copyfile(build / f"{source}.debug", out / f"{name}.debug")
            for src, dst in zip(release.kits(release.revision[:10], platform), release.kits(release.tag, platform), strict=True):
                shutil.copy(build / src, out / dst)

            already_on_github = published is not None and all(n in published for n in release.files(platform))
            build_records_match = already_on_github and all(
                published[n] == f"sha256:{sha256(out / n)}"
                for n in (f"metadata{suffix}.json", f"build{suffix}.json", f"{name}.debug", *release.kits(release.tag, platform))
            )
            unpack_name, tarball_name = f"leap-unpack-{release.tag}-{platform}", f"{name}.tar.zst"
            unpack_sha = record["binaries"]["leap-unpack"]["sha256"]
            if (
                build_records_match
                and kept is not None
                and (kept / unpack_name).is_file()
                and (kept / tarball_name).is_file()
                and sha256(kept / unpack_name) == unpack_sha
                and published[unpack_name] == f"sha256:{unpack_sha}"
                and published[tarball_name] == f"sha256:{sha256(kept / tarball_name)}"
            ):
                _link_or_copy(kept / unpack_name, out / unpack_name)
                _link_or_copy(kept / tarball_name, out / tarball_name)
            else:
                run("tar", "-C", tmp, "-xzf", build / f"{source}.tar.gz")
                (Path(tmp) / source).rename(Path(tmp) / name)
                (Path(tmp) / name / "metadata.json").write_text(tagged_meta)
                # Publish the same executable we checked inside the build. Keep it in the tar as well.
                shutil.copyfile(Path(tmp) / name / "bin/leap-unpack", out / unpack_name)
                # One sorted tar stream, owned by root, at the commit's time.
                with open(out / tarball_name, "wb") as f, subprocess.Popen(
                    ["tar", "-C", tmp, "--sort=name", f"--mtime=@{epoch}", "--owner=0", "--group=0",
                     "--numeric-owner", "-cf", "-", name], stdout=subprocess.PIPE,
                ) as tar:
                    subprocess.run(["zstd", "-q", "-T4", "-15", "--long=27", "-c"], stdin=tar.stdout, stdout=f, check=True)
                if tar.returncode:
                    raise Refused(f"packing {name} failed")
                shutil.rmtree(Path(tmp) / name)

            sources_name = release.sources(platform)
            sources_store = out.parent.parent / ".kit-sources"
            published_sources = (
                published[sources_name].removeprefix("sha256:")
                if build_records_match and published is not None and published[sources_name].startswith("sha256:")
                else None
            )
            candidate = (
                kept / sources_name
                if kept is not None and (kept / sources_name).is_file()
                else (sources_store / published_sources if published_sources else None)
            )
            if published_sources is not None and candidate is not None and candidate.is_file() and sha256(candidate) == published_sources:
                _link_or_copy(candidate, out / sources_name)
            else:
                kit_sources.pack(kit_sources.rows(platform, release.patches), sources_store, out / sources_name, int(epoch))
                if (
                    build_records_match
                    and published is not None
                    and published_sources is not None
                    and published_sources != sha256(out / sources_name)
                    and platform in whole_published
                    and (kept is None or not (kept / sources_name).is_file())
                    and published[unpack_name] == f"sha256:{sha256(out / unpack_name)}"
                    and published[tarball_name] == f"sha256:{sha256(out / tarball_name)}"
                ):
                    dl = Path(tmp) / f"dl-{platform}"
                    dl.mkdir()
                    run("gh", "release", "download", release.tag, "-R", REPO, "-p", sources_name, "-D", dl)
                    downloaded = dl / sources_name
                    if not downloaded.is_file() or sha256(downloaded) != published_sources:
                        raise Refused(f"{release.tag} is published without this {sources_name}")
                    sources_store.mkdir(parents=True, exist_ok=True)
                    part = sources_store / f"{published_sources}.part.{os.getpid()}"
                    shutil.copyfile(downloaded, part)
                    part.replace(sources_store / published_sources)
                    downloaded.replace(out / sources_name)
    (out / "SHA256SUMS").write_text(sums(release, out, list(release.builds)))


def sums(release: Release, out: Path, platforms: list[str]) -> str:
    """The SHA256SUMS of RELEASE's downloads of PLATFORMS in OUT."""
    return "".join(f"{sha256(out / name)}  {name}\n" for p in platforms for name in release.downloads(p))


def state(tag: str) -> str:
    """TAG's GitHub Release: `none`, `draft` or `public`."""
    releases = json.loads(run("gh", "release", "list", "-R", REPO, "--limit", "100", "--json", "tagName,isDraft"))
    return next(("draft" if r["isDraft"] else "public" for r in releases if r["tagName"] == tag), "none")


def lacking(release: Release, out: Path, published: dict[str, str] | None = None) -> list[str]:
    """The files of OUT that the public RELEASE lacks, in the order they are added, by the SHA-256 GitHub records of each
    file it stores. The files it has are OUT's, x86-64's among them always. SHA256SUMS says which platforms it has whole; it
    is replaced last, so that one of an addition that broke off has its files as far as they came, and a release without
    SHA256SUMS has every platform's."""
    assets = dict(published) if published is not None else published_assets(release.tag)
    platforms = list(release.builds)  # linux-x86_64 first
    whole, listed = platforms, assets.pop("SHA256SUMS", None)
    if listed is not None:
        subsets = (
            [platforms[0], *(p for p, keep in zip(platforms[1:], mask, strict=True) if keep)]
            for mask in itertools.product((False, True), repeat=len(platforms) - 1)
        )
        known = {f"sha256:{hashlib.sha256(sums(release, out, ps).encode()).hexdigest()}": ps for ps in subsets}
        if listed not in known:
            raise Refused(f"{release.tag} is published without this SHA256SUMS")
        whole = known[listed]
    names = []
    for platform in platforms:
        for name in release.files(platform):
            digest = assets.pop(name, None)
            if digest is None and platform not in whole:
                names.append(name)
            elif digest != f"sha256:{sha256(out / name)}":
                raise Refused(f"{release.tag} is published without this {name}")
    if assets:
        raise Refused(f"{release.tag} is published with {', '.join(sorted(assets))} too")
    return names if listed is not None and whole == platforms else [*names, "SHA256SUMS"]


def add(release: Release, out: Path, names: list[str]) -> None:
    """OUT's files NAMES, which the public RELEASE lacks, added to it one by one, each in the place of what a broken upload
    left of it, SHA256SUMS last and in the other's: until then install.sh finds no build of the new platform. An install in the moment between the two SHA256SUMS fails, and succeeds
    when it is run again."""
    for name in names:
        run("gh", "release", "upload", release.tag, "-R", REPO, "--clobber", out / name)


def upload(release: Release, out: Path, current: str | None = None, published: dict[str, str] | None = None) -> bool:
    """RELEASE's draft with OUT's files, made afresh; false when it is public already, with the same files, those of a
    platform it lacked added."""
    match current if current is not None else state(release.tag):
        case "public":
            add(release, out, lacking(release, out, published))
            return False
        case "draft":
            run("gh", "release", "delete", release.tag, "-R", REPO, "--yes")
    with tempfile.NamedTemporaryFile("w", suffix=".md") as f:
        f.write(notes(release))
        f.flush()
        run("gh", "release", "create", release.tag, "-R", REPO, "--draft", "--target", release.revision, "--title", f"leap {release.tag}",
            "--notes-file", f.name, out / "SHA256SUMS", *(out / name for p in release.builds for name in release.files(p)))
    return True


def expose(releases: list[Release], drafts: list[Release]) -> None:
    """DRAFTS made public, all or none: a stop meanwhile waits, and when one fails those before it are drafts again. The
    others of RELEASES are public since an earlier run."""
    stops: list[int] = []
    before = signal.signal(signal.SIGTERM, lambda s, _: stops.append(s))
    public: list[Release] = []
    try:
        for release in drafts:
            public.append(release)
            run("gh", "release", "edit", release.tag, "-R", REPO, "--draft=false", f"--latest={str(release.line == 'main').lower()}")
    except subprocess.CalledProcessError as e:
        stuck = [release.tag for release in releases if release not in drafts]
        for release in public:
            try:
                run("gh", "release", "edit", release.tag, "-R", REPO, "--draft=true")
            except subprocess.CalledProcessError:
                stuck.append(release.tag)
        raise Refused(f"{public[-1].tag} could not be made public ({e})" + (f"; {' and '.join(stuck)} may be public on GitHub: run this again" if stuck else "; none is public")) from e
    finally:
        signal.signal(signal.SIGTERM, before)
    if stops:
        sys.exit(143)


def keep(made: Path, out: Path) -> None:
    """MADE, a TAG's files, as OUT, which an earlier run may have left: the same files then, but for a platform added since."""
    if not out.exists():
        made.rename(out)
        return
    names, there = {f.name for f in made.iterdir()}, {f.name for f in out.iterdir()}
    same = there if there == names else there - {"SHA256SUMS"}
    if not there <= names or any(sha256(made / n) != sha256(out / n) for n in same):
        raise Refused(f"{out} holds other files than the published ones")
    for n in sorted(names - same):
        (made / n).replace(out / n)


def pull_request(number: str) -> dict[str, object]:
    query = ('query($n: Int!) { repository(owner: "zksecurity", name: "leap") { pullRequest(number: $n) { '
             'merged state isInMergeQueue autoMergeRequest { enabledAt } } } }')
    found: dict[str, object] = json.loads(run("gh", "api", "graphql", "-F", f"n={number}", "-f", f"query={query}"))["data"]["repository"]["pullRequest"]
    return found


def queued(pr: dict[str, object]) -> bool:
    return bool(pr["isInMergeQueue"]) or pr["autoMergeRequest"] is not None


def listed(releases: list[Release]) -> dict[str, str]:
    """The lists of releases with every TAG: main's Lean version first, which index.sh wants listed when it adds another."""
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copy(HERE / "tags.txt", tmp)
        for release in sorted(releases, key=lambda r: r.line != "main"):
            run("bash", HERE / "index.sh", tmp, release.tag, *release.patches)
        lists = {name: (Path(tmp) / name).read_text() for name in ("tags.txt", "versions.txt")}
    for release in releases:
        active_patch = release.patches[-1] if release.line == "main" else None
        for patch in release.patches:
            status = "active" if patch == active_patch else "-"
            if f"{release.tag} {patch}" not in lists["tags.txt"].splitlines() or not re.search(
                    rf"^{re.escape(patch)} {re.escape(release.tag)} {status}$", lists["versions.txt"], re.M):
                raise Refused(f"the lists of releases would not offer {release.tag} for Lean {patch} ({status})")
    return lists


def enlist(version: str, releases: list[Release], lists: dict[str, str]) -> None:
    """LISTS landed on main as one pull request. A run again after a failure goes on with the branch release-lists-VERSION
    and its open pull request."""
    for name, text in lists.items():
        (HERE / name).write_text(text)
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
    # A stop is an exit like any other: this run's staging goes.
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))
    out.mkdir(parents=True, exist_ok=True)
    lock = open(out / ".lock", "w")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if "T3CODE_THREAD_ID" not in os.environ:
            raise Refused("T3CODE_THREAD_ID names the thread the lists' pull request reports to")
        for killed in out.glob(".staging-*"):
            shutil.rmtree(killed)
        releases = grouped(version, [Path(b).resolve() for b in args[2:]])
        git("fetch", "-q", "origin", *(f"refs/heads/{r.line}:refs/remotes/origin/{r.line}" for r in releases))
        for release in releases:
            check(release)
        lists = listed(releases)
        with tempfile.TemporaryDirectory(prefix=".staging-", dir=out) as staging:
            plans: list[tuple[Release, str, dict[str, str] | None]] = []
            for release in releases:
                current = state(release.tag)
                published = published_assets(release.tag) if current == "public" else None
                make(release, Path(staging) / release.tag, out / release.tag, published)
                plans.append((release, current, published))
            expose(releases, [release for release, current, published in plans if upload(release, Path(staging) / release.tag, current, published)])
            enlist(version, releases, lists)
            for release in releases:
                keep(Path(staging) / release.tag, out / release.tag)
    except BlockingIOError:
        print(f"release/publish.py: another run works in {out}", file=sys.stderr)
        return 1
    except (Refused, kit_sources.Refused, subprocess.CalledProcessError, OSError, KeyError) as e:
        print(f"release/publish.py: {e}", file=sys.stderr)
        return 1
    print(f"release/publish.py: {' and '.join(r.tag for r in releases)} published")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
