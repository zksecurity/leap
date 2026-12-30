#!/usr/bin/env python3
"""changelog.py TAG=COMMIT...: makes the CHANGELOG section of a leap version, whose release for each Lean version is TAG, built from COMMIT.

Between releases, each change has its entries in a file of its own, `changelog.d/TOPIC.md` (CONTRIBUTING.md). This joins the entries that the
COMMITs have there, in the order of the files' names, into one section of this checkout's CHANGELOG.md, below "Unreleased", and takes them
out of the files here, of which the empty ones go. An entry that only some COMMITs have starts with `**4.37 only**`, for the Lean version of
its TAG, unless it says so itself. An entry that no COMMIT has is of a later change and stays for the next release.

Entries can also stand under "Unreleased" in CHANGELOG.md itself. Those of the first COMMIT come first in the section. The others that stand
there here are of later changes: each moves into a file of its own, named by its words, so that nothing is left there.
Those that only another COMMIT has are named on stderr, to be added by hand if the release is to tell of them: they can be of that branch
alone, or the older words of one that an earlier section has.

An entry that an earlier section of CHANGELOG.md has already is refused: the COMMIT then still has it from before that release. So is one that
is there twice. Nothing is written before all is read.

The section depends on the arguments alone. So every branch gets the same one, and merging one into the other has nothing to decide."""
from __future__ import annotations

from collections import Counter
import hashlib
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
FILES = "changelog.d"
UNRELEASED = "## Unreleased"


class Refused(Exception):
    """Why there is no section."""


def git(root: Path, *args: str) -> str:
    done = subprocess.run(["git", "-C", str(root), *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if done.returncode:
        raise Refused(f"git {' '.join(args)}: {done.stderr.strip()}")
    return done.stdout


def entries(name: str, text: str) -> list[str]:
    """The entries of a file: each a line that starts with `- `, with the indented lines below it."""
    found: list[str] = []
    for line in text.splitlines():
        if line.startswith("- ") and line[2:].strip():
            found.append(line.rstrip())
        elif line.startswith("  ") and line.strip() and found:
            found[-1] += "\n" + line.rstrip()
        elif line.strip():
            raise Refused(f"{name}: not an entry, which is one line that starts with `- `, or a part of one, which is indented: {line[:80]!r}")
    if not found:
        raise Refused(f"{name}: no entry")
    return found


def files(root: Path, commit: str) -> dict[str, str]:
    """The files of entries that `commit` has, by name."""
    names = git(root, "ls-tree", "-z", "--name-only", commit, f"{FILES}/").split("\0")[:-1]
    if odd := [name for name in names if not name.endswith(".md")]:
        raise Refused(f"{commit}: not a file of entries: {', '.join(odd)}")
    return {name: git(root, "show", f"{commit}:{name}") for name in names}


def unreleased(text: str) -> tuple[str, list[str], str]:
    """A changelog before the entries under "Unreleased", these, and what follows."""
    found = re.fullmatch(rf"(.*?^{UNRELEASED}\n)(.*?)(^## .*|\Z)", text, re.M | re.S)
    if not found:
        raise Refused(f"CHANGELOG.md has no heading `{UNRELEASED}`")
    before, inside, after = found.groups()
    return before, entries("CHANGELOG.md", inside) if inside.strip() else [], after


def without(those: list[str], taken: list[str]) -> list[str]:
    """`those` without the entries `taken`, each of which takes one away."""
    left = list(those)
    for entry in taken:
        if entry in left:
            left.remove(entry)
    return left


ONLY = re.compile(r"^- \*\*[^*]+ only\*\*: ")


def only(entry: str, tags: list[str]) -> str:
    """`entry` as one of the releases `tags` alone."""
    if ONLY.match(entry):
        return entry
    versions = " and ".join(tag.rsplit("-", 1)[0] for tag in tags)
    return f"- **{versions} only**: {entry[2:]}"


def words(entry: str) -> str:
    """`entry` apart from the versions it is of."""
    return ONLY.sub("- ", entry)


def parts(text: str) -> set[str]:
    """What stands in a changelog, each entry whole."""
    return {words(part.strip("\n")) for part in re.split(r"\n(?=\S)", text)}


def twice(where: str, those: list[str]) -> None:
    if again := [entry for entry, n in Counter(map(words, those)).items() if n > 1]:
        raise Refused(f"{where} more than once:\n" + "\n".join(again))


def file_of(entry: str) -> str:
    """The name of a file for `entry` alone, the same wherever it is made."""
    topic = "-".join(re.findall(r"[a-z0-9]+", words(entry).lower())[:6])
    return f"{FILES}/{topic}-{hashlib.sha256(entry.encode()).hexdigest()[:8]}.md"


def section(root: Path, releases: dict[str, str]) -> list[str]:
    """Make the section of `releases`, each tag's commit. Returns what is to be looked at by hand."""
    path, folder = root / "CHANGELOG.md", root / FILES
    here_files = {file: entries(f"{FILES}/{file.name}", file.read_text()) for file in folder.glob("*")}
    before, here, after = unreleased(path.read_text())
    for tag in releases:
        if re.search(rf"^## (?:[^\n]*, )?{re.escape(tag)}(?:,|$)", after, re.M):
            raise Refused(f"CHANGELOG.md has a section {tag} already")

    listed = [unreleased(git(root, "show", f"{commit}:CHANGELOG.md"))[1] for commit in releases.values()]
    had = {tag: {name: entries(name, text) for name, text in files(root, commit).items()} for tag, commit in releases.items()}
    for tag in releases:
        twice(f"the commit of {tag} has these", (listed[0] if tag == next(iter(releases)) else []) + sum(had[tag].values(), []))
    released, left = list(listed[0]), dict(here_files)
    for name in sorted(set().union(*had.values())):
        # Each entry once, as the first release that has it orders them.
        made = list(dict.fromkeys(entry for tag in releases for entry in had[tag].get(name, [])))
        for entry in made:
            tags = [tag for tag in releases if entry in had[tag].get(name, [])]
            released.append(entry if len(tags) == len(releases) else only(entry, tags))
        if (file := root / name) in left:
            left[file] = without(left[file], made)
    if not released:
        raise Refused("no entry")
    twice("the commits have these in different places, or a release would tell of them", released)
    if again := [entry for entry in released if words(entry) in parts(after)]:
        raise Refused("an earlier section has these already, so take them out of the release's commit, which should follow the last release's:\n" + "\n".join(again))
    for entry in without(here, listed[0]):
        file = root / file_of(entry)
        if entry not in left.setdefault(file, []):
            left[file].append(entry)

    path.write_text(f"{before}\n## {', '.join(releases)}\n\n" + "\n".join(released) + f"\n\n{after}".rstrip("\n") + "\n")
    for file, kept in left.items():
        if kept and kept != here_files.get(file):
            folder.mkdir(exist_ok=True)
            file.write_text("\n".join(kept) + "\n")
        elif not kept:
            file.unlink()
    known = parts(path.read_text()) | {words(entry) for kept in left.values() for entry in kept}
    return [f"{tag}'s CHANGELOG.md has this under Unreleased, and this checkout nowhere: {entry}"
            for tag, there in list(zip(releases, listed))[1:] for entry in there if words(entry) not in known]


def main(args: list[str]) -> int:
    releases = dict(arg.split("=", 1) for arg in args if re.fullmatch(r"[0-9]+\.[0-9]+-[0-9]+\.[0-9]+=[^=]+", arg))
    if not args or len(releases) != len(args):
        print("usage: changelog.py TAG=COMMIT..., such as 4.37-0.19=main 4.36-0.19=lean-4.36", file=sys.stderr)
        return 2
    try:
        for note in section(ROOT, releases):
            print(f"changelog.py: {note}", file=sys.stderr)
    except Refused as why:
        print(f"changelog.py: {why}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
