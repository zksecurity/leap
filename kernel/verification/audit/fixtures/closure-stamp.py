#!/usr/bin/env python3
"""The closure-stamp check accepts the committed stamp and rejects each planted change to it."""
from pathlib import Path
import posixpath
import runpy
import subprocess

audit = Path(__file__).resolve().parents[1]
checker = runpy.run_path(str(audit / "check-closure-stamp.py"))
check = checker["check"]
REFINEMENT = checker["REFINEMENT"]
STAMP = checker["STAMP"]


def full(path):
    return posixpath.normpath(f"{REFINEMENT}/{path}")


def ls(directory):
    out = subprocess.check_output(["git", "ls-tree", "-r", "-z", "--full-tree", "--name-only", "HEAD", "--",
                                   full(directory) + "/"])
    return [posixpath.relpath(p, REFINEMENT) for p in out.decode().split("\0") if p]


def reader(edits):
    def read(path):
        try:
            data = subprocess.run(["git", "cat-file", "blob", f"HEAD:{full(path)}"], check=True,
                                  capture_output=True).stdout
        except subprocess.CalledProcessError:
            raise FileNotFoundError(path)
        return edits[path](data.decode()).encode() if path in edits else data
    return read


def lines(edit):
    return lambda text: "\n".join(edit(text.split("\n")))


def sha_row(rows, path):
    return next(i for i, line in enumerate(rows) if line.endswith(f"  {path}"))


def altered(rows):
    i = sha_row(rows, "generated/Kernel/FunsExternal.lean")
    rows[i] = ("0" if rows[i][0] != "0" else "1") + rows[i][1:]
    return rows


def removed(rows):
    del rows[sha_row(rows, "models/KernelModel/BigUint.lean")]
    return rows


def malformed(rows):
    i = sha_row(rows, "generated/Kernel/Funs.lean")
    rows[i] = rows[i].replace("  ", " ", 1)
    return rows


def extra(rows):
    rows.append(rows[sha_row(rows, "generated/Kernel/Funs.lean")].replace("Funs.lean", "Funs2.lean"))
    return rows


def duplicated(rows):
    return rows + ["[counts]"]


def generated(rows):
    i = rows.index("[generated_stamp]") + 1
    rows[i] = rows[i] + "0"
    return rows


def reject(name, edits, reason):
    try:
        check(reader(edits), ls)
    except ValueError as error:
        if reason not in str(error):
            raise SystemExit(f"{name}: rejected for another reason: {error}")
        print(f"{name}: {str(error).splitlines()[0]}")
    else:
        raise SystemExit(f"{name}: accepted")


check(reader({}), ls)
print("committed: accepted")
reject("digest altered", {STAMP: lines(altered)}, "generated/Kernel/FunsExternal.lean: digest")
reject("row removed", {STAMP: lines(removed)}, "models/KernelModel/BigUint.lean: no [sha256] row")
reject("row malformed", {STAMP: lines(malformed)}, "malformed [sha256] row")
reject("row added", {STAMP: lines(extra)}, "generated/Kernel/Funs2.lean: [sha256] row for a file the generator")
reject("section twice", {STAMP: lines(duplicated)}, "section [counts] appears twice")
reject("generated stamp", {STAMP: lines(generated)}, "[generated_stamp] differs")
