"""python3 -m unittest test_publish, in release/: publish.py against a git repository of its own and a stand-in for gh."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
from typing import Any
import unittest

from kit_sources import COMPONENTS, components_for, recipes_for
from test_licenses import GMP, IM, KIT_PINNED, PINNED, kit_files, license_files, pack_kit

HERE = Path(__file__).resolve().parent

# GitHub: its releases {tag: {draft, target, latest, files}} and calls in $STATE; `gh release edit` fails while
# $STATE/fail-edit names the tag. A merged list pull request is on main at once, unless $STATE/dropped exists.
GH = r'''#!/usr/bin/env python3
import hashlib, json, os, shutil, subprocess, sys
from pathlib import Path
S = Path(os.environ["STATE"]); args = sys.argv[1:]
db = json.loads((S / "releases.json").read_text()) if (S / "releases.json").exists() else {}
with open(S / "calls", "a") as f: f.write(" ".join(args[:3]) + "\n")
def option(name): return args[args.index(name) + 1]
def save(): (S / "releases.json").write_text(json.dumps(db))
match args[:2]:
    case ["release", "list"]: print(json.dumps([{"tagName": t, "isDraft": r["draft"]} for t, r in db.items()]))
    case ["release", "create"]:
        files = [Path(a) for a in args if a.startswith(os.environ["OUT"])]
        store = S / "assets" / args[2]; shutil.rmtree(store, ignore_errors=True); store.mkdir(parents=True)
        for f in files: shutil.copy(f, store)
        db[args[2]] = {"draft": "--draft" in args, "target": option("--target"), "latest": False, "notes": Path(option("--notes-file")).read_text(),
                       "files": sorted(f.name for f in files)}; save()
    case ["release", "delete"]: del db[args[2]]; save()
    case ["release", "upload"]:
        assert not db[args[2]]["draft"]
        for f in (Path(a) for a in args if a.startswith(os.environ["OUT"])):
            store = S / "assets" / args[2] / f.name
            if store.exists():
                if "--clobber" not in args: sys.exit(f"{f.name} already exists")
                store.unlink()  # gh deletes the old one before it uploads the new one
            if (S / "fail-upload").exists() and (S / "fail-upload").read_text() == f.name: sys.exit("no network")
            with open(S / "uploads", "a") as log: log.write(f"{args[2]} {f.name}\n")
            shutil.copy(f, store); db[args[2]]["files"] = sorted({*db[args[2]]["files"], f.name}); save()
    case ["release", "download"]:
        pattern, dest = option("-p"), Path(option("-D"))
        shutil.copy(S / "assets" / args[2] / pattern, dest / pattern)
    case ["release", "edit"]:
        if (S / "fail-edit").exists() and f"{args[2]} {args[5]}" in (S / "fail-edit").read_text().splitlines(): sys.exit("no network")
        db[args[2]].update(draft="--draft=true" in args, latest="--latest=true" in args); save()
        if (S / "kill-at").exists() and (S / "kill-at").read_text() == args[2]: os.kill(os.getppid(), int((S / "signal").read_text()))
    case ["pr", "list"]: print((S / "pr").read_text() if (S / "pr").exists() else "")
    case ["pr", "create"]:
        (S / "pr").write_text("9"); (S / "pr-body").write_text(option("--body")); (S / "pr-branch").write_text(option("--head"))
        print("https://github.com/zksecurity/leap/pull/9")
    case ["pr", "merge"]: (S / "queued").touch()
    case ["api", path] if "/releases/tags/" in path:
        print(json.dumps({"assets": [{"name": f.name, "state": "uploaded", "digest": None if (S / "no-digest").exists() and (S / "no-digest").read_text() == f.name else "sha256:" + hashlib.sha256(f.read_bytes()).hexdigest()}
                                     for f in sorted((S / "assets" / path.split("/")[-1]).iterdir())]}))
    case ["api", "graphql"]:
        q, dropped = (S / "queued").exists(), (S / "dropped").exists()
        if q and not dropped:
            subprocess.run(["git", "-C", os.environ["ORIGIN"], "update-ref", "refs/heads/main", "refs/heads/" + (S / "pr-branch").read_text()], check=True)
        print(json.dumps({"data": {"repository": {"pullRequest": {"merged": q and not dropped, "state": "OPEN",
              "isInMergeQueue": q and not dropped, "autoMergeRequest": None}}}}))
    case _: sys.exit(f"gh {args}")
'''


class Publish(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.t = Path(tmp.name)
        self.state, self.out, self.repo = self.t / "state", self.t / "out", self.t / "repo"
        for d in (self.state, self.t / "bin", self.repo / "release", self.repo / "leap/lean-meta"):
            d.mkdir(parents=True)
        (self.t / "bin/gh").write_text(GH)
        (self.t / "bin/gh").chmod(0o755)
        self.env = dict(os.environ, PATH=f"{self.t}/bin:{os.environ['PATH']}", STATE=str(self.state), OUT=str(self.out), ORIGIN=str(self.t / "origin.git"),
                        T3CODE_THREAD_ID="the-thread", **{f"GIT_{w}_{k}": v for w in ("AUTHOR", "COMMITTER") for k, v in (("NAME", "t"), ("EMAIL", "t@t"))})
        for name in ("publish.py", "licenses.py", "kit_sources.py", "check-pgo.py", "index.sh"):
            shutil.copy(HERE / name, self.repo / "release")
        self.write("release/old-branches.txt", "lean-4.36\n")
        self.write("release/tags.txt", "4.36-0.14 4.36.0\n4.37-0.14 4.37.0\n")
        self.write("release/versions.txt", "4.36.0 4.36-0.14 -\n4.37.0 4.37-0.14 active\n")
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.37.0\n")
        self.write("leap/lean-meta/lean-patches.tsv", "4.37.0\t" + "a" * 40 + "\t0x40100000\n")
        self.write("CHANGELOG.md", "# Changelog\n\n## Unreleased\n\n## 4.37-0.15, 4.36-0.15\n\n- Fast.\n\n## 4.37-0.14\n\n- Old.\n")
        self.originals()
        for f in {*PINNED, *KIT_PINNED}:
            (self.repo / f).parent.mkdir(parents=True, exist_ok=True)
            self.write(f, f"the text of {f}\n")
        subprocess.run(["git", "init", "-q", "--bare", "-b", "main", self.t / "origin.git"], check=True)
        self.git("init", "-q", "-b", "main")
        self.git("remote", "add", "origin", str(self.t / "origin.git"))
        self.git("add", ".")
        self.git("commit", "-qm", "main")
        self.git("switch", "-qc", "lean-4.36")
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        (self.repo / "leap/lean-meta/lean-patches.tsv").unlink()
        self.git("rm", "-q", "leap/lean-meta/lean-patches.tsv")
        self.git("commit", "-qam", "older")
        self.old = self.trained("lean-4.36")
        self.git("switch", "-q", "main")
        self.main = self.trained("main")
        self.b37, self.b36 = self.build(self.main, "4.37.0"), self.build(self.old, "4.36.0")

    def write(self, name: str, text: str) -> None:
        (self.repo / name).write_text(text)

    def originals(self) -> None:
        """release/kit-sources of the kits that `build` makes."""
        there = self.t / "there"
        there.mkdir()
        rows: list[str] = []
        all_recipes = {f for p in COMPONENTS for f in recipes_for(p)}
        for place in sorted({place for places in COMPONENTS.values() for place in places} | {f"lean-{v}/{f}" for v in ("4.36.0", "4.37.0", "4.37.1") for f in all_recipes}):
            f = there / str(len(rows))
            f.write_text(f"the original {place}\n")
            rows.append(f"{hashlib.sha256(f.read_bytes()).hexdigest()}\t{place}\t{f.as_uri()}\n")
        (self.repo / "release/kit-sources").mkdir()
        self.write("release/kit-sources/README.md", "Sources.\n")
        self.write("release/kit-sources/sources.tsv", "# columns\n" + "".join(rows))
        self.write("release/kit-sources/libraries.tsv", "".join(f"{hashlib.sha256(GMP.encode()).hexdigest()}\t{p}\tlib/libgmp.a\t..4.37\n" for p in COMPONENTS))

    def git(self, *args: str) -> str:
        return subprocess.run(["git", "-C", str(self.repo), *args], check=True, capture_output=True, text=True, env=self.env).stdout.strip()

    def trained(self, branch: str) -> str:
        """The checkout's head with a profile trained on it, on origin as BRANCH."""
        trained = self.git("rev-parse", "HEAD")
        (self.repo / "leap/pgo").mkdir(parents=True)
        self.write("leap/pgo/leap.profdata.zst", f"counts of {branch}")
        self.write("leap/pgo/training.txt", f"sum of {branch}\nrustc 1\n{trained}\nx86\ncrates\n")
        self.git("add", "leap/pgo")
        self.git("commit", "-qm", "profile")
        self.git("push", "-q", "origin", branch)
        return self.git("rev-parse", "HEAD")

    def build(self, revision: str, lean: str, platform: str = "linux-x86_64", patches: list[str] | None = None) -> Path:
        """release/build.sh's directory of REVISION."""
        d = self.t / f"build-{lean}-{platform}"
        shutil.rmtree(d, ignore_errors=True)
        name = f"leap-{revision[:10]}-{platform}"
        (d / name / "bin").mkdir(parents=True)
        kits = {}
        names = []
        for patch in patches or [lean]:
            kit = d / f"leap-kit-{revision[:10]}-{patch}-{platform}.tar.zst"
            names.append(kit.name)
            kit_files(d / "kit", f"{revision} {patch} {platform}")
            pack_kit(d / "kit", kit)
            kits[patch] = {"sha256": hashlib.sha256(kit.read_bytes()).hexdigest(), "abi": "a" * 64, "loaders": "b" * 64}
        meta_obj: dict[str, Any] = {"revision": revision, "toolchain": f"leanprover/lean4:v{lean}",
                                    "platform": platform, "executableKits": kits}
        if patches is not None:
            meta_obj["patches"] = patches
        meta = json.dumps(meta_obj)
        for f in (d / "metadata.json", d / name / "metadata.json"):
            f.write_text(meta)
        binaries = {b: f"{b} {lean} {platform}".encode() for b in ("leap-elab", "leap-launch", "leap-unpack")}
        for binary, content in binaries.items():
            (d / name / "bin" / binary).write_bytes(content)
            (d / name / "bin" / binary).chmod(0o755)
        (d / name / "bin/leantar").write_bytes(IM)
        record: dict[str, Any] = {"licenses": license_files(d / name), "environment": {"SOURCE_DATE_EPOCH": "1797989055"}, "target": "x86", "rustc": {"version": "rustc 1"},
                                  "binaries": {b: {"sha256": hashlib.sha256(content).hexdigest()} for b, content in binaries.items()}}
        debug = f"debug {lean} {platform}".encode()
        (d / f"{name}.debug").write_bytes(debug)
        record["binaries"]["leap-elab"]["buildId"] = revision
        record["debug"] = {"sha256": hashlib.sha256(debug).hexdigest(), "size": len(debug), "buildId": revision}
        if platform == "linux-x86_64" and self.git("ls-tree", revision, "--", "leap/pgo/training.txt"):
            sha, _, trained, host, *_ = self.git("show", f"{revision}:leap/pgo/training.txt").splitlines()
            record["pgo"] = {"hashMismatches": 0, "sha256": sha, "revision": trained, "host": host}
        (d / "build.json").write_text(json.dumps(record))
        subprocess.run(["tar", "-C", d, "-czf", d / f"{name}.tar.gz", name], check=True)
        shutil.rmtree(d / name)
        (d / "SHA256SUMS").write_text(subprocess.run(["sha256sum", f"{name}.tar.gz", f"{name}.debug", *names], cwd=d, check=True, capture_output=True, text=True).stdout)
        return d

    def test_a_kit_without_a_license_text_is_refused(self) -> None:
        kit = next(self.b37.glob("*.tar.zst"))
        with tempfile.TemporaryDirectory() as tmp:
            kit_files(Path(tmp) / "kit", "one")
            (Path(tmp) / "kit/third-party/GPL-3.0.txt").unlink()
            pack_kit(Path(tmp) / "kit", kit)
        digest = hashlib.sha256(kit.read_bytes()).hexdigest()
        archive, debug = next(self.b37.glob("*.tar.gz")), next(self.b37.glob("*.debug"))
        with tempfile.TemporaryDirectory() as tmp:  # the build says it of itself, as one without the text would
            subprocess.run(["tar", "-C", tmp, "-xzf", archive], check=True)
            [root] = Path(tmp).iterdir()
            meta = json.loads((root / "metadata.json").read_text())
            meta["executableKits"]["4.37.0"]["sha256"] = digest
            for f in (root / "metadata.json", self.b37 / "metadata.json"):
                f.write_text(json.dumps(meta))
            subprocess.run(["tar", "-C", tmp, "-czf", archive, root.name], check=True)
        (self.b37 / "SHA256SUMS").write_text(subprocess.check_output(["sha256sum", archive.name, debug.name, kit.name], cwd=self.b37, text=True))
        status, err = self.publish(self.b36, self.b37)
        self.assertEqual(status, 1)
        self.assertIn("lacks license texts, or has others than its commit: third-party/GPL-3.0.txt", err)

    def test_a_kit_without_its_source_is_refused(self) -> None:
        for name, gone, why in (("libraries.tsv", "linux-x86_64\tlib/libgmp.a", "has GNU libraries whose source release/kit-sources does not have: lib/libgmp.a"),
                                ("sources.tsv", "lean-4.36.0/flake.nix", "sources.tsv lacks lean-4.36.0/flake.nix"),
                                ("sources.tsv", "gmp-6.3.0.tar.bz2", "sources.tsv lacks gmp-6.3.0.tar.bz2")):
            with self.subTest(gone):
                whole = (self.repo / "release/kit-sources" / name).read_text()
                self.write(f"release/kit-sources/{name}", "".join(row for row in whole.splitlines(True) if gone not in row))
                self.pushed("one less")
                self.refused(why, self.b36, self.b37)
                self.write(f"release/kit-sources/{name}", whole)
                self.pushed("all again")

    def test_a_changed_original_is_refused(self) -> None:
        (self.t / "there/0").write_text("another file at the address\n")
        self.refused("has other bytes", self.b36, self.b37)

    def test_swapped_kit(self) -> None:
        kit = next(self.b37.glob("*.tar.zst"))
        kit.write_bytes(next(self.b36.glob("*.tar.zst")).read_bytes())
        self.refused("SHA256SUMS is not of its", self.b36, self.b37)
        archive = next(self.b37.glob("*.tar.gz"))
        (self.b37 / "SHA256SUMS").write_text(subprocess.check_output(["sha256sum", archive.name, next(self.b37.glob("*.debug")).name, kit.name], cwd=self.b37, text=True))
        self.refused("metadata.json does not match", self.b36, self.b37)

    def publish(self, *builds: Path) -> tuple[int, str]:
        r = subprocess.run([sys.executable, "-B", str(self.repo / "release/publish.py"), "0.15", str(self.out), *map(str, builds)],
                           capture_output=True, text=True, env=self.env, timeout=60)
        return r.returncode, r.stderr

    def releases(self) -> dict[str, Any]:
        f = self.state / "releases.json"
        found: dict[str, Any] = json.loads(f.read_text()) if f.exists() else {}
        return found

    def listed(self) -> str:
        return subprocess.run(["git", "-C", str(self.t / "origin.git"), "show", "main:release/versions.txt"], check=True, capture_output=True, text=True).stdout

    def refused(self, why: str, *builds: Path) -> None:
        """The publication of BUILDS stops with WHY, before anything is on GitHub."""
        status, err = self.publish(*builds)
        self.assertEqual(status, 1, err)
        self.assertIn(why, err)
        self.assertEqual((self.releases(), (self.state / "pr").exists(), self.left()), ({}, False, []))

    def left(self) -> list[str]:
        return sorted(p.name for p in self.out.iterdir() if p.name not in (".lock", ".kit-sources"))

    def pushed(self, message: str) -> None:
        """The checkout's changes on origin's main."""
        self.git("commit", "-qam", message)
        self.git("push", "-q", "origin", "main")

    def test_a_build_without_a_license_text_is_refused(self) -> None:
        name = f"leap-{self.main[:10]}-linux-x86_64"
        archive = self.b37 / f"{name}.tar.gz"
        for gone, recorded in (("LICENSES", True), ("third-party/crates/im-15.1.0/LICENCE.md", True), ("third-party/leap-kernel/NOTICE", False),
                               ("third-party/libuv/LICENSE-tree.h", False), ("third-party/musl/COPYRIGHT", False)):
            with self.subTest(gone):
                self.b37 = self.build(self.main, "4.37.0")
                with tempfile.TemporaryDirectory() as d:
                    subprocess.run(["tar", "-C", d, "-xzf", archive], check=True)
                    (Path(d) / name / gone).unlink()
                    subprocess.run(["tar", "-C", d, "-czf", archive, name], check=True)
                if not recorded:  # the build never had it: its commit does
                    record = json.loads((self.b37 / "build.json").read_text())
                    del record["licenses"][gone]
                    (self.b37 / "build.json").write_text(json.dumps(record))
                (self.b37 / "SHA256SUMS").write_text(subprocess.run(["sha256sum", archive.name, f"{name}.debug", next(self.b37.glob("leap-kit-*.tar.zst")).name], cwd=self.b37, check=True, capture_output=True, text=True).stdout)
                status, err = self.publish(self.b36, self.b37)
                self.assertEqual(status, 1)
                self.assertIn("lacks license texts", err)
                self.assertIn(gone, err)
        self.assertEqual(self.releases(), {})

    def test_every_lean_version_becomes_public_and_listed_together(self) -> None:
        arm = self.build(self.main, "4.37.0", "linux-aarch64")
        self.assertEqual(self.publish(self.b36, arm, self.b37), (0, "release/publish.py: waiting for pull request #9 to merge the lists of releases\n"))
        new, old = self.releases()["4.37-0.15"], self.releases()["4.36-0.15"]
        self.assertEqual((new["draft"], new["target"], new["latest"]), (False, self.main, True))
        self.assertEqual((old["draft"], old["target"], old["latest"]), (False, self.old, False))
        self.assertEqual(new["files"], ["SHA256SUMS", "build-linux-aarch64.json", "build.json",
                                        "leap-4.37-0.15-linux-aarch64.debug", "leap-4.37-0.15-linux-aarch64.tar.zst",
                                        "leap-4.37-0.15-linux-x86_64.debug", "leap-4.37-0.15-linux-x86_64.tar.zst",
                                        "leap-kit-4.37-0.15-4.37.0-linux-aarch64.tar.zst", "leap-kit-4.37-0.15-4.37.0-linux-x86_64.tar.zst",
                                        "leap-kit-sources-4.37-0.15-linux-aarch64.tar", "leap-kit-sources-4.37-0.15-linux-x86_64.tar",
                                        "leap-unpack-4.37-0.15-linux-aarch64", "leap-unpack-4.37-0.15-linux-x86_64",
                                        "metadata-linux-aarch64.json", "metadata.json"])
        for tag in ("4.36-0.15", "4.37-0.15"):
            folder = self.state / "assets" / tag
            self.assertEqual(len((folder / "SHA256SUMS").read_text().splitlines()), 5 if tag.startswith("4.36") else 10)
            subprocess.run(["sha256sum", "-c", "--quiet", "SHA256SUMS"], cwd=folder, check=True)
            for archive in folder.glob("leap-[0-9]*.tar.zst"):
                name = archive.name.removesuffix(".tar.zst")
                unpack = folder / name.replace("leap-", "leap-unpack-", 1)
                packed = subprocess.check_output(["tar", "--zstd", "-xOf", archive, f"{name}/bin/leap-unpack"])
                self.assertEqual(packed, unpack.read_bytes())
        self.assertTrue(new["notes"].startswith("- Fast.\n") and "sh -s -- 4.37-0.15" in new["notes"])
        self.assertTrue(old["notes"].startswith("- Fast.\n") and "sh -s -- 4.36-0.15" in old["notes"])
        self.assertEqual(json.loads((self.out / "4.36-0.15/metadata.json").read_text())["tag"], "4.36-0.15")
        inside = subprocess.run(["tar", "--zstd", "-tf", self.out / "4.36-0.15/leap-4.36-0.15-linux-x86_64.tar.zst"], capture_output=True, text=True, check=True).stdout
        self.assertIn("leap-4.36-0.15-linux-x86_64/bin/leap-elab\n", inside)
        self.assertEqual(self.listed(), "4.36.0 4.36-0.15 -\n4.37.0 4.37-0.15 active\n")
        self.assertIn("4.36-0.15 and 4.37-0.15.\n\nThread: the-thread", (self.state / "pr-body").read_text())
        # Both drafts are there before the first is made public.
        calls = (self.state / "calls").read_text().splitlines()
        self.assertGreater(min(i for i, c in enumerate(calls) if c.startswith("release edit")), max(i for i, c in enumerate(calls) if c.startswith("release create")))

    def test_one_lean_version_alone_is_refused(self) -> None:
        self.refused("no linux-x86_64 build for Lean 4.36", self.b37)
        self.refused("no linux-x86_64 build for Lean 4.37", self.b36, self.build(self.main, "4.37.0", "linux-aarch64"))

    def test_builds_that_do_not_belong_are_refused(self) -> None:
        self.refused("Lean 4.35.0, which leap does not maintain", self.b36, self.b37, self.build(self.main, "4.35.0"))
        self.refused("two builds of Lean 4.37", self.b36, self.b37, self.b37)
        self.refused(f"{self.old} is not on origin/main", self.b36, self.other(self.old))

    def other(self, revision: str) -> Path:
        shutil.rmtree(self.t / "build-4.37.0-linux-x86_64")
        return self.build(revision, "4.37.0")

    def test_a_build_labelled_as_another_lean_version_is_refused(self) -> None:
        # main's build a second time, its sidecar metadata alone changed; main is on lean-4.36 too.
        self.git("push", "-q", "origin", "main:lean-4.36", "--force")
        wrong = self.t / "wrong"
        shutil.copytree(self.b37, wrong)
        meta = json.loads((wrong / "metadata.json").read_text())
        (wrong / "metadata.json").write_text(json.dumps({**meta, "toolchain": "leanprover/lean4:v4.36.0"}))
        self.refused(f"{self.main} builds leanprover/lean4:v4.37.0, not Lean 4.36.0", self.b37, wrong)
        self.git("push", "-q", "origin", f"{self.old}:lean-4.36", "--force")
        (wrong / "metadata.json").write_text(json.dumps({**meta, "platform": "linux-aarch64"}))
        self.refused(f"lacks leap-{self.main[:10]}-linux-aarch64.debug", self.b36, self.b37, wrong)
        (self.b36 / "metadata.json").write_text(json.dumps({**json.loads((self.b36 / "metadata.json").read_text()), "leapmeta": "x"}))
        self.refused("metadata.json is not its tarball's", self.b36, self.b37)

    def test_the_first_releases_after_a_new_lean_version_are_listed(self) -> None:
        self.write("release/tags.txt", "4.36-0.14 4.36.0\n")
        self.write("release/versions.txt", "4.36.0 4.36-0.14 active\n")
        self.pushed("4.37 has no release yet")
        self.finishes()

    def test_a_missing_changelog_section_stops_both(self) -> None:
        self.write("CHANGELOG.md", "# Changelog\n\n## 4.37-0.15\n\n- Fast.\n\n## 4.36-0.15\n\n## 4.37-0.14, 4.36-0.14\n\n- Old.\n")
        self.pushed("a section without a word")
        self.refused("CHANGELOG.md has no section 4.36-0.15", self.b36, self.b37)

    def test_a_tag_of_another_commit_stops_both(self) -> None:
        self.git("tag", "4.36-0.15", self.main)
        self.git("push", "-q", "origin", "4.36-0.15")
        self.refused(f"4.36-0.15 names {self.main}", self.b36, self.b37)

    def test_a_damaged_build_stops_both(self) -> None:
        with open(next(self.b36.glob("*.tar.gz")), "ab") as f:
            f.write(b"x")
        self.refused("SHA256SUMS is not of its", self.b36, self.b37)

    def test_a_build_without_its_profile_stops_both(self) -> None:
        record = json.loads((self.b36 / "build.json").read_text())
        for changed, why in (({"pgo": None}, "Missing release profile record"),
                             ({"pgo": {**record["pgo"], "hashMismatches": 3}}, "Refresh the release profile"),
                             ({"pgo": json.loads((self.b37 / "build.json").read_text())["pgo"]}, "does not match the candidate's checked-in profile")):
            with self.subTest(why=why):
                (self.b36 / "build.json").write_text(json.dumps({**record, **changed}))
                self.refused(why, self.b36, self.b37)

    def test_debug_file_is_required_and_matches_the_build(self) -> None:
        arm = self.build(self.main, "4.37.0", "linux-aarch64")
        debug = next(arm.glob("*.debug"))
        record = json.loads((arm / "build.json").read_text())
        for field in ("buildId", "size", "sha256"):
            with self.subTest(field=field):
                (arm / "build.json").write_text(json.dumps({**record, "debug": {**record["debug"], field: "other"}}))
                self.refused(f"build.json does not match {debug.name}", self.b36, self.b37, arm)
        (arm / "build.json").write_text(json.dumps(record))
        debug.write_bytes(b"other")
        self.refused("SHA256SUMS is not of its", self.b36, self.b37, arm)
        debug.unlink()
        self.refused(f"lacks {debug.name}", self.b36, self.b37, arm)

    def test_a_record_of_other_binaries_stops_both(self) -> None:
        # build.json of another build of the same commit: its profile says nothing about the tarball's binaries.
        arm = self.build(self.main, "4.37.0", "linux-aarch64")
        for build in (self.b36, arm):
            kept = (build / "build.json").read_text()
            record = json.loads(kept)
            for binary in ("leap-elab", "leap-launch", "leap-unpack"):
                others = {b: r for b, r in record["binaries"].items() if b != binary}
                for binaries in ({**others, binary: {"sha256": "0" * 64}}, others):
                    with self.subTest(build=build.name, binaries=binaries):
                        (build / "build.json").write_text(json.dumps({**record, "binaries": binaries}))
                        self.refused(f"build.json is not of its tarball's {binary}", self.b36, self.b37, arm)
            (build / "build.json").write_text(kept)

    def test_a_change_after_the_training_stops_both(self) -> None:
        self.write("leap/fix.rs", "a fix")
        self.git("add", "leap/fix.rs")
        self.pushed("a fix without a new profile")
        self.refused("Release sources differ from the training revision", self.b36, self.other(self.git("rev-parse", "HEAD")))

    def test_a_commit_without_a_profile_stops_both(self) -> None:
        self.git("rm", "-rq", "leap/pgo")
        self.pushed("no profile")
        revision = self.git("rev-parse", "HEAD")
        self.refused(f"{revision} has no release profile", self.b36, self.other(revision))

    def drafts(self) -> dict[str, bool]:
        return {t: r["draft"] for t, r in self.releases().items()}

    def finishes(self) -> None:
        """A run after a failure publishes both, and lists them."""
        self.assertEqual(self.publish(self.b36, self.b37), (0, "release/publish.py: waiting for pull request #9 to merge the lists of releases\n"))
        self.assertEqual(self.drafts(), {"4.36-0.15": False, "4.37-0.15": False})
        self.assertIn("4.36-0.15 -\n4.37.0 4.37-0.15 active", self.listed())
        self.assertEqual(self.left(), ["4.36-0.15", "4.37-0.15"])

    def test_when_the_second_cannot_be_public_the_first_is_a_draft_again(self) -> None:
        (self.state / "fail-edit").write_text("4.37-0.15 --draft=false")
        status, err = self.publish(self.b36, self.b37)
        self.assertEqual((status, self.drafts(), self.left()), (1, {"4.36-0.15": True, "4.37-0.15": True}, []))
        self.assertIn("none is public", err)
        self.assertNotIn("0.15", self.listed())
        (self.state / "fail-edit").unlink()
        self.finishes()

    def test_a_first_release_that_stays_public_is_named_and_a_second_run_finishes(self) -> None:
        (self.state / "fail-edit").write_text("4.37-0.15 --draft=false\n4.36-0.15 --draft=true")
        status, err = self.publish(self.b36, self.b37)
        self.assertEqual((status, self.drafts()), (1, {"4.36-0.15": False, "4.37-0.15": True}))
        self.assertIn("4.36-0.15 may be public on GitHub: run this again", err)
        # Once more, its rollback possible now: the first one is public since before.
        (self.state / "fail-edit").write_text("4.37-0.15 --draft=false")
        status, err = self.publish(self.b36, self.b37)
        self.assertEqual((status, self.drafts()), (1, {"4.36-0.15": False, "4.37-0.15": True}))
        self.assertIn("4.36-0.15 may be public on GitHub: run this again", err)
        (self.state / "fail-edit").unlink()
        self.finishes()

    def test_a_stop_or_a_kill_between_the_two(self) -> None:
        # A stop waits until both are public; a kill (a lost host) leaves the first one, and the next run finishes.
        for sent, status, first_run in ((signal.SIGTERM, 143, False), (signal.SIGKILL, -9, True)):
            with self.subTest(sent=sent):
                self.doCleanups()
                self.setUp()
                (self.state / "kill-at").write_text("4.36-0.15")
                (self.state / "signal").write_text(str(int(sent)))
                self.assertEqual(self.publish(self.b36, self.b37)[0], status)
                self.assertEqual(self.drafts(), {"4.36-0.15": False, "4.37-0.15": first_run})
                self.assertNotIn("0.15", self.listed())
                (self.state / "kill-at").unlink()
                self.finishes()

    def test_the_maintained_versions_are_origin_mains(self) -> None:
        self.write("release/old-branches.txt", "")
        self.refused("this checkout is not origin/main's in release/old-branches.txt", self.b37)
        self.git("checkout", "-q", "release/old-branches.txt")
        # main gained an older line since this checkout.
        self.git("switch", "-qc", "newer")
        self.write("release/old-branches.txt", "lean-4.36\nlean-4.35\n")
        self.git("commit", "-qam", "one more")
        self.git("push", "-q", "origin", "newer:main")
        self.git("switch", "-q", "main")
        self.refused("this checkout is not origin/main's in release/old-branches.txt", self.b36, self.b37)

    def test_a_published_tag_with_other_files_is_refused(self) -> None:
        self.assertEqual(self.publish(self.b36, self.b37)[0], 0)
        self.git("fetch", "-q", "origin")
        self.git("reset", "-q", "--hard", "origin/main")
        record = json.loads((self.b36 / "build.json").read_text())
        (self.b36 / "build.json").write_text(json.dumps({**record, "environment": {"SOURCE_DATE_EPOCH": "1"}}))
        status, err = self.publish(self.b36, self.b37)
        self.assertEqual(status, 1)
        self.assertIn("4.36-0.15 is published without this", err)

    def test_a_published_tarball_with_other_bytes_is_refused(self) -> None:
        self.assertEqual(self.publish(self.b36, self.b37)[0], 0)
        self.git("fetch", "-q", "origin")
        self.git("reset", "-q", "--hard", "origin/main")
        with open(self.state / "assets/4.37-0.15/leap-4.37-0.15-linux-x86_64.tar.zst", "ab") as f:
            f.write(b"x")
        status, err = self.publish(self.b36, self.b37)
        self.assertEqual(status, 1)
        self.assertIn("4.37-0.15 is published without this leap-4.37-0.15-linux-x86_64.tar.zst", err)

    def again(self, *builds: Path) -> tuple[int, str]:
        """publish.py in a checkout of the main that has the lists; `uploads` starts anew."""
        (self.state / "uploads").unlink(missing_ok=True)
        self.git("fetch", "-q", "origin")
        self.git("reset", "-q", "--hard", "origin/main")
        return self.publish(*builds)

    def uploads(self) -> list[str]:
        """The files uploaded one by one, as `TAG NAME`."""
        return (self.state / "uploads").read_text().splitlines() if (self.state / "uploads").exists() else []

    ARM = ["metadata-linux-aarch64.json", "build-linux-aarch64.json", "leap-4.37-0.15-linux-aarch64.tar.zst",
           "leap-unpack-4.37-0.15-linux-aarch64", "leap-4.37-0.15-linux-aarch64.debug", "leap-kit-sources-4.37-0.15-linux-aarch64.tar",
           "leap-kit-4.37-0.15-4.37.0-linux-aarch64.tar.zst"]

    def test_a_platform_that_came_later_is_added(self) -> None:
        self.assertEqual(self.publish(self.b36, self.b37)[0], 0)
        store = self.state / "assets/4.37-0.15"
        before = {f.name: f.read_bytes() for f in store.iterdir()}
        arm37 = self.build(self.main, "4.37.0", "linux-aarch64")
        for added in ([*self.ARM, "SHA256SUMS"], []):  # the second time it finds all there
            self.assertEqual(self.again(self.b36, self.b37, arm37), (0, ""))
            self.assertEqual(self.uploads(), [f"4.37-0.15 {name}" for name in added])
            after = {f.name: f.read_bytes() for f in store.iterdir()}
            self.assertEqual(sorted(after.keys() - before.keys()), sorted(self.ARM))
            self.assertEqual([n for n in before if after[n] != before[n]], ["SHA256SUMS"])
            self.assertTrue(after["SHA256SUMS"].startswith(before["SHA256SUMS"]))
            self.assertEqual(subprocess.run(["sha256sum", "-c", "--quiet", "SHA256SUMS"], cwd=store).returncode, 0)
            self.assertEqual({f.name: f.read_bytes() for f in (self.out / "4.37-0.15").iterdir()}, after)
        self.assertFalse(self.releases()["4.37-0.15"]["draft"])
        # The other Lean version's follows on its own, and none goes again.
        arm36 = self.build(self.old, "4.36.0", "linux-aarch64")
        self.assertEqual(self.again(self.b36, self.b37, arm37, arm36), (0, ""))
        self.assertIn("leap-4.36-0.15-linux-aarch64.tar.zst", self.releases()["4.36-0.15"]["files"])
        status, err = self.again(self.b36, self.b37, arm37)
        self.assertEqual((status, "4.36-0.15 is published without this SHA256SUMS" in err), (1, True), err)
        self.assertEqual((self.state / "calls").read_text().count("pr create"), 1)

    def test_an_addition_that_broke_off_is_finished_with_what_it_lacks(self) -> None:
        self.assertEqual(self.publish(self.b36, self.b37)[0], 0)
        arm, store, wanted = self.build(self.main, "4.37.0", "linux-aarch64"), self.state / "assets/4.37-0.15", [*self.ARM, "SHA256SUMS"]
        x86 = {f.name: f.read_bytes() for f in store.iterdir() if f.name != "SHA256SUMS"}
        for i, name in enumerate(wanted):  # it breaks off at each file, SHA256SUMS gone from the release at the last
            (self.state / "fail-upload").write_text(name)
            self.assertEqual(self.again(self.b36, self.b37, arm)[0], 1)
            self.assertEqual(self.uploads(), [f"4.37-0.15 {n}" for n in wanted[max(i - 1, 0):i]])
            self.assertEqual({n: (store / n).read_bytes() for n in x86}, x86)
            there = {f.name for f in store.iterdir()}
            self.assertTrue(self.ARM[-2] in there or self.ARM[-1] not in there)  # no kit without its source
        self.assertFalse((store / "SHA256SUMS").exists())
        (self.state / "fail-upload").unlink()
        self.assertEqual(self.again(self.b36, self.b37, arm), (0, ""))
        self.assertEqual(self.uploads(), ["4.37-0.15 SHA256SUMS"])
        self.assertEqual(subprocess.run(["sha256sum", "-c", "--quiet", "SHA256SUMS"], cwd=store).returncode, 0)
        self.assertEqual(len((store / "SHA256SUMS").read_text().splitlines()), 10)

    def test_a_public_release_that_lost_a_file_is_refused_and_not_filled_again(self) -> None:
        self.assertEqual(self.publish(self.b36, self.b37)[0], 0)
        arm, store = self.build(self.main, "4.37.0", "linux-aarch64"), self.state / "assets/4.37-0.15"
        kept = {f.name: f.read_bytes() for f in store.iterdir()}
        for gone in (["metadata.json"], ["build.json"], ["leap-kit-4.37-0.15-4.37.0-linux-x86_64.tar.zst"], ["leap-4.37-0.15-linux-x86_64.debug"],
                     ["leap-unpack-4.37-0.15-linux-x86_64"], ["leap-4.37-0.15-linux-x86_64.tar.zst"],
                     list(kept), ["leap-4.37-0.15-linux-x86_64.tar.zst", "SHA256SUMS"]):
            for name in gone:
                (store / name).unlink()
            for builds in ((self.b36, self.b37), (self.b36, self.b37, arm)):
                with self.subTest(gone=gone, builds=len(builds)):
                    status, err = self.again(*builds)
                    self.assertEqual((status, self.uploads()), (1, []), err)
                    self.assertIn("4.37-0.15 is published without this", err)
            for name in gone:
                (store / name).write_bytes(kept[name])
        # Checksums of ARM's build alone, or of none, are no release's.
        for sums in (f"{'0' * 64}  leap-4.37-0.15-linux-aarch64.tar.zst\n", ""):
            (store / "SHA256SUMS").write_text(sums)
            self.assertIn("published without this SHA256SUMS", self.again(self.b36, self.b37, arm)[1])
        # SHA256SUMS goes only once all of ARM's files are there.
        (store / "SHA256SUMS").unlink()
        self.assertIn("published without this metadata-linux-aarch64.json", self.again(self.b36, self.b37, arm)[1])
        self.assertEqual(self.uploads(), [])

    def test_a_file_without_a_digest_is_not_taken_for_a_missing_one(self) -> None:
        self.assertEqual(self.publish(self.b36, self.b37)[0], 0)
        arm = self.build(self.main, "4.37.0", "linux-aarch64")
        (self.state / "assets/4.37-0.15/metadata-linux-aarch64.json").write_text("{}")
        for name in ("SHA256SUMS", "metadata-linux-aarch64.json"):
            (self.state / "no-digest").write_text(name)
            status, err = self.again(self.b36, self.b37, arm)
            self.assertEqual((status, self.uploads()), (1, []), err)
            self.assertIn(f"{name}, of which GitHub records no digest", err)

    def test_nothing_is_added_to_a_release_of_other_files(self) -> None:
        self.assertEqual(self.publish(self.b36, self.b37)[0], 0)
        arm, store = self.build(self.main, "4.37.0", "linux-aarch64"), self.state / "assets/4.37-0.15"
        (store / "build.json").write_text("{}")
        self.assertIn("4.37-0.15 is published without this build.json", self.again(self.b36, self.b37, arm)[1])
        self.assertFalse((store / "leap-4.37-0.15-linux-aarch64.tar.zst").exists())

    def test_lists_dropped_from_the_queue_fail_and_a_second_run_lands_them(self) -> None:
        (self.state / "dropped").touch()
        status, err = self.publish(self.b36, self.b37)
        self.assertEqual(status, 1)
        self.assertIn("left the merge queue unmerged", err)
        (self.state / "dropped").unlink()
        self.git("reset", "-q", "--hard", "origin/main")
        self.assertEqual(self.publish(self.b36, self.b37)[0], 0)
        self.assertIn("4.37-0.15 active", self.listed())

    def test_multi_patch_release_lists_all_patches_and_marks_newest_active(self) -> None:
        self.write("leap/lean-meta/lean-patches.tsv", "4.37.0\t" + "a" * 40 + "\t0x40100000\n4.37.1\t" + "b" * 40 + "\t0x40100010\n")
        self.git("commit", "-qam", "add 4.37.1 patch")
        # Retrain profile for new commit.
        shutil.rmtree(self.repo / "leap/pgo")
        rev = self.trained("main")
        wrong = self.build(rev, "4.37.0", patches=["4.37.0"])
        self.refused("lists patches ['4.37.0', '4.37.1'], not ['4.37.0']", self.b36, wrong)
        good = self.build(rev, "4.37.0", patches=["4.37.0", "4.37.1"])
        metadata = good / "metadata.json"
        data = json.loads(metadata.read_text())
        kits = data["executableKits"]
        second = kits.pop("4.37.1")
        metadata.write_text(json.dumps(data))
        self.refused("compiler kits do not match", self.b36, good)
        kits["4.37.1"] = kits["4.37.0"]
        metadata.write_text(json.dumps(data))
        self.refused("metadata.json does not match", self.b36, good)
        kits["4.37.1"] = second
        metadata.write_text(json.dumps(data))
        self.assertEqual(self.publish(self.b36, good)[0], 0)
        store = self.state / "assets/4.37-0.15"
        for patch, entry in data["executableKits"].items():
            kit = store / f"leap-kit-4.37-0.15-{patch}-linux-x86_64.tar.zst"
            self.assertEqual(hashlib.sha256(kit.read_bytes()).hexdigest(), entry["sha256"])
        self.assertEqual(subprocess.run(["sha256sum", "-c", "--quiet", "SHA256SUMS"], cwd=store).returncode, 0)
        self.assertEqual(
            self.listed(),
            "4.36.0 4.36-0.15 -\n4.37.0 4.37-0.15 -\n4.37.1 4.37-0.15 active\n",
        )
        tags = subprocess.run(["git", "-C", str(self.t / "origin.git"), "show", "main:release/tags.txt"], check=True, capture_output=True, text=True).stdout
        self.assertIn("4.37-0.15 4.37.0\n", tags)
        self.assertIn("4.37-0.15 4.37.1\n", tags)
        self.assertIn("Leap for Lean 4.37.0, 4.37.1.", self.releases()["4.37-0.15"]["notes"])
        arm = self.build(rev, "4.37.0", "linux-aarch64", patches=["4.37.0", "4.37.1"])
        mac = self.build(rev, "4.37.0", "darwin-aarch64", patches=["4.37.0", "4.37.1"])
        # Add darwin-aarch64 first, then linux-aarch64, verifying arbitrary platform addition order.
        self.assertEqual(self.again(self.b36, good, mac), (0, ""))
        self.assertEqual(self.again(self.b36, good, arm, mac), (0, ""))
        for platform, b in (("linux-aarch64", arm), ("darwin-aarch64", mac)):
            for patch, entry in json.loads((b / "metadata.json").read_text())["executableKits"].items():
                kit = store / f"leap-kit-4.37-0.15-{patch}-{platform}.tar.zst"
                self.assertEqual(hashlib.sha256(kit.read_bytes()).hexdigest(), entry["sha256"])
        self.assertEqual(subprocess.run(["sha256sum", "-c", "--quiet", "SHA256SUMS"], cwd=store).returncode, 0)
        self.assertEqual(len((store / "SHA256SUMS").read_text().splitlines()), 18)
        for platform in COMPONENTS:
            components = components_for(platform, ["4.37.0", "4.37.1"])
            packed = subprocess.check_output(["tar", "-tf", store / f"leap-kit-sources-4.37-0.15-{platform}.tar"], text=True).splitlines()
            self.assertEqual({p.split("/")[1] for p in packed}, {"README.md", "libraries.tsv", "sources.tsv", *(c.split("/")[0] for c in components), "lean-4.37.0", "lean-4.37.1"})

    def build_with_gmp(self, revision: str, lean: str, platform: str, gmp_bytes: bytes) -> Path:
        """A build whose kit carries GMP_BYTES as lib/libgmp.a."""
        d = self.build(revision, lean, platform)
        kit = next(d.glob("leap-kit-*.tar.zst"))
        with tempfile.TemporaryDirectory() as tmp:
            kit_files(Path(tmp) / "kit", f"{revision} {lean} {platform}")
            (Path(tmp) / "kit/lib/libgmp.a").write_bytes(gmp_bytes)
            pack_kit(Path(tmp) / "kit", kit)
        digest = hashlib.sha256(kit.read_bytes()).hexdigest()
        archive, debug = next(d.glob("*.tar.gz")), next(d.glob("*.debug"))
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(["tar", "-C", tmp, "-xzf", archive], check=True)
            [root] = Path(tmp).iterdir()
            meta = json.loads((root / "metadata.json").read_text())
            meta["executableKits"][lean]["sha256"] = digest
            for f in (root / "metadata.json", d / "metadata.json"):
                f.write_text(json.dumps(meta))
            subprocess.run(["tar", "-C", tmp, "-czf", archive, root.name], check=True)
        (d / "SHA256SUMS").write_text(subprocess.check_output(["sha256sum", archive.name, debug.name, kit.name], cwd=d, text=True))
        return d

    def test_adding_darwin_after_kit_sources_update_leaves_linux_files_alone(self) -> None:
        arm36 = self.build(self.old, "4.36.0", "linux-aarch64")
        arm37 = self.build(self.main, "4.37.0", "linux-aarch64")
        self.assertEqual(self.publish(self.b36, arm36, self.b37, arm37), (0, "release/publish.py: waiting for pull request #9 to merge the lists of releases\n"))
        before = {
            tag: {f.name: f.read_bytes() for f in (self.state / "assets" / tag).iterdir()}
            for tag in ("4.36-0.15", "4.37-0.15")
        }

        # Update kit-sources tables on main after Linux is public: distinct darwin libgmp.a per Lean version.
        self.git("fetch", "-q", "origin")
        self.git("reset", "-q", "--hard", "origin/main")
        gmp36, gmp37 = b"darwin-gmp-436", b"darwin-gmp-437"
        self.write("release/kit-sources/README.md", "Sources updated for darwin 4.36 and 4.37.\n")
        self.write(
            "release/kit-sources/libraries.tsv",
            f"{hashlib.sha256(GMP.encode()).hexdigest()}\tlinux-x86_64\tlib/libgmp.a\t..4.37\n"
            f"{hashlib.sha256(GMP.encode()).hexdigest()}\tlinux-aarch64\tlib/libgmp.a\t..4.37\n"
            f"{hashlib.sha256(gmp36).hexdigest()}\tdarwin-aarch64\tlib/libgmp.a\t4.36\n"
            f"{hashlib.sha256(gmp37).hexdigest()}\tdarwin-aarch64\tlib/libgmp.a\t4.37\n",
        )
        self.pushed("split darwin libgmp.a by Lean version")

        # Each version's libgmp.a is refused in the other version's darwin kit.
        wrong_mac36 = self.build_with_gmp(self.old, "4.36.0", "darwin-aarch64", gmp37)
        mac37 = self.build_with_gmp(self.main, "4.37.0", "darwin-aarch64", gmp37)
        status, err = self.again(self.b36, arm36, wrong_mac36, self.b37, arm37, mac37)
        self.assertEqual((status, self.uploads()), (1, []), err)
        self.assertIn("has GNU libraries whose source release/kit-sources does not have: lib/libgmp.a", err)

        mac36 = self.build_with_gmp(self.old, "4.36.0", "darwin-aarch64", gmp36)
        wrong_mac37 = self.build_with_gmp(self.main, "4.37.0", "darwin-aarch64", gmp36)
        status, err = self.again(self.b36, arm36, mac36, self.b37, arm37, wrong_mac37)
        self.assertEqual((status, self.uploads()), (1, []), err)
        self.assertIn("has GNU libraries whose source release/kit-sources does not have: lib/libgmp.a", err)

        # Adding darwin to the already-public Linux releases succeeds and leaves every Linux file byte-identical.
        mac37 = self.build_with_gmp(self.main, "4.37.0", "darwin-aarch64", gmp37)
        self.assertEqual(self.again(self.b36, arm36, mac36, self.b37, arm37, mac37), (0, ""))
        self.assertTrue(all("darwin-aarch64" in u or u.endswith(" SHA256SUMS") for u in self.uploads()), self.uploads())
        for tag, patch, formula, other_formula in (
            ("4.36-0.15", "4.36.0", "homebrew/gmp-4.36.rb", "homebrew/gmp.rb"),
            ("4.37-0.15", "4.37.0", "homebrew/gmp.rb", "homebrew/gmp-4.36.rb"),
        ):
            store = self.state / "assets" / tag
            after = {f.name: f.read_bytes() for f in store.iterdir()}
            for name, content in before[tag].items():
                if name != "SHA256SUMS":
                    self.assertEqual(after[name], content, f"{tag} {name} changed")
            self.assertTrue(after["SHA256SUMS"].startswith(before[tag]["SHA256SUMS"]))
            self.assertEqual(subprocess.run(["sha256sum", "-c", "--quiet", "SHA256SUMS"], cwd=store).returncode, 0)
            self.assertEqual({f.name: f.read_bytes() for f in (self.out / tag).iterdir()}, after)
            packed = subprocess.check_output(["tar", "-tf", store / f"leap-kit-sources-{tag}-darwin-aarch64.tar"], text=True).splitlines()
            prefix = f"leap-kit-sources-{tag}-darwin-aarch64/"
            names = {p.removeprefix(prefix) for p in packed}
            self.assertIn(formula, names)
            self.assertNotIn(other_formula, names)
            self.assertIn(f"lean-{patch}/script/prepare-llvm-macos.sh", names)

    def test_adding_darwin_from_fresh_out_after_kit_sources_update(self) -> None:
        self.assertEqual(self.publish(self.b36, self.b37)[0], 0)
        before = {
            tag: {f.name: f.read_bytes() for f in (self.state / "assets" / tag).iterdir()}
            for tag in ("4.36-0.15", "4.37-0.15")
        }
        self.git("fetch", "-q", "origin")
        self.git("reset", "-q", "--hard", "origin/main")
        self.write("release/kit-sources/README.md", "Updated README.\n")
        self.pushed("update README after Linux publish")

        # Remove the local out/TAG directories so publish.py must obtain the already-public kit-sources from GitHub.
        for tag in ("4.36-0.15", "4.37-0.15"):
            shutil.rmtree(self.out / tag)
        mac36 = self.build(self.old, "4.36.0", "darwin-aarch64")
        mac37 = self.build(self.main, "4.37.0", "darwin-aarch64")

        # Interrupt right at SHA256SUMS (gh --clobber deletes the old SHA256SUMS first); retry must still recover
        # using the verified durable copy in OUT/.kit-sources without touching Linux's published files.
        (self.state / "fail-upload").write_text("SHA256SUMS")
        self.assertEqual(self.again(self.b36, mac36, self.b37, mac37)[0], 1)
        self.assertFalse((self.state / "assets/4.36-0.15/SHA256SUMS").exists())
        (self.state / "fail-upload").unlink()

        self.assertEqual(self.again(self.b36, mac36, self.b37, mac37), (0, ""))
        self.assertTrue(all("darwin-aarch64" in u or u.endswith(" SHA256SUMS") for u in self.uploads()), self.uploads())
        self.assertEqual([u for u in self.uploads() if u.startswith("4.36-0.15 ")], ["4.36-0.15 SHA256SUMS"])
        for tag in ("4.36-0.15", "4.37-0.15"):
            store = self.state / "assets" / tag
            after = {f.name: f.read_bytes() for f in store.iterdir()}
            for name, content in before[tag].items():
                if name != "SHA256SUMS":
                    self.assertEqual(after[name], content, f"{tag} {name} changed")
            self.assertEqual(subprocess.run(["sha256sum", "-c", "--quiet", "SHA256SUMS"], cwd=store).returncode, 0)
            self.assertEqual({f.name: f.read_bytes() for f in (self.out / tag).iterdir()}, after)

        # A tampered published kit-sources archive on GitHub is still refused.
        with open(self.state / "assets/4.37-0.15/leap-kit-sources-4.37-0.15-linux-x86_64.tar", "ab") as f:
            f.write(b"x")
        status, err = self.again(self.b36, mac36, self.b37, mac37)
        self.assertEqual((status, self.uploads()), (1, []), err)
        self.assertIn("4.37-0.15 is published without this", err)


if __name__ == "__main__":
    unittest.main()
