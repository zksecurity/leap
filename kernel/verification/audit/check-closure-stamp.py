#!/usr/bin/env python3
"""Check that the closure stamp `inventory/m1-closure.stamp` is current at a Git revision.

The stamp must have each section once, a `[generated_stamp]` section equal to `generated/Kernel/Generated.stamp`, and
a `[sha256]` section of `<digest>  <path>` rows whose paths are exactly the files `generate_inventory.py` digests
(`closure_digest_names`), each with its SHA-256 at the revision. Every failure is reported; the exit status is 1 when
there is one.
"""
import argparse
import hashlib
from pathlib import Path, PurePosixPath
import posixpath
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "refinement" / "scripts"))
from generate_inventory import closure_digest_names  # noqa: E402

REFINEMENT = "kernel/verification/refinement"
STAMP = "inventory/m1-closure.stamp"
SECTIONS = ["generated_stamp", "callback_site_exclusions", "counts", "sha256"]


def stamp_errors(read, ls):
    """`read(path)` gives a file's bytes and `ls(directory)` the files below it, both relative to the refinement root."""
    errors = []
    text = read(STAMP).decode()
    sections, current = {}, None
    for line in text.splitlines():
        if m := re.fullmatch(r"\[(\w+)\]", line):
            current = m.group(1)
            if current in sections:
                errors.append(f"section [{current}] appears twice")
            sections[current] = []
        elif current is not None:
            sections[current].append(line)
    if sorted(sections) != sorted(SECTIONS):
        errors.append(f"sections {sorted(sections)} differ from {sorted(SECTIONS)}")
    generated = read("generated/Kernel/Generated.stamp").decode().splitlines()
    if [line for line in sections.get("generated_stamp", []) if line] != generated:
        errors.append("[generated_stamp] differs from generated/Kernel/Generated.stamp")
    rows = {}
    for line in sections.get("sha256", []):
        if not line:
            continue
        m = re.fullmatch(r"([0-9a-f]{64})  (\S+)", line)
        if not m:
            errors.append(f"malformed [sha256] row: {line!r}")
        elif m.group(2) in rows:
            errors.append(f"{m.group(2)}: two [sha256] rows")
        else:
            rows[m.group(2)] = m.group(1)
    models = [p for p in ls("models/KernelModel") if PurePosixPath(p).parent == PurePosixPath("models/KernelModel")
              and p.endswith(".lean")]
    expected = set(closure_digest_names(models))
    for path in sorted(expected - rows.keys()):
        errors.append(f"{path}: no [sha256] row")
    for path in sorted(rows.keys() - expected):
        errors.append(f"{path}: [sha256] row for a file the generator does not digest")
    for path in sorted(expected & rows.keys()):
        digest = hashlib.sha256(read(path)).hexdigest()
        if digest != rows[path]:
            errors.append(f"{path}: digest {digest} differs from the stamp's {rows[path]}")
    return errors


def check(read, ls):
    errors = stamp_errors(read, ls)
    if errors:
        raise ValueError("\n".join(errors))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", help="candidate commit or tree")
    revision = parser.parse_args().revision

    def full(path):
        return posixpath.normpath(f"{REFINEMENT}/{path}")

    def read(path):
        try:
            return subprocess.run(["git", "cat-file", "blob", f"{revision}:{full(path)}"], check=True,
                                  capture_output=True).stdout
        except subprocess.CalledProcessError:
            raise FileNotFoundError(path)

    def ls(directory):
        out = subprocess.check_output(["git", "ls-tree", "-r", "-z", "--full-tree", "--name-only", revision, "--",
                                       full(directory) + "/"])
        return [posixpath.relpath(p, REFINEMENT) for p in out.decode().split("\0") if p]

    try:
        check(read, ls)
    except ValueError as error:
        print(error)
        sys.exit(1)
    print("closure stamp current")
