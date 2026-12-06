#!/usr/bin/env python3
"""Ratchet Lean heartbeat debt above the default 200,000-heartbeat limit.

Run with --update after reducing or removing an option to refresh the baseline.
Zero means unlimited in Lean, so it is greater than every finite limit.
"""

import argparse
from collections import defaultdict
from pathlib import Path
import os
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
CAP = 200_000
HEADER = "# file\tdeclaration (- for file scope)\tmaxHeartbeats\n"
OPTION = re.compile(r"\bset_option\s+maxHeartbeats\b")
VALUE = re.compile(r"\s+(\d[\d_]*)(?![\w])")
DECLARATION = re.compile(
    r"^[ \t]*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|lemma|def|abbrev|opaque|instance|example)\b"
    r"[ \t]*(«[^»]+»|[\w'.]+)?", re.MULTILINE
)


def code_only(source):
    """Blank comments and strings, preserving positions and line breaks."""
    result = list(source)
    index = 0
    depth = 0
    quoted = False
    line_comment = False
    while index < len(source):
        pair = source[index:index + 2]
        char = source[index]
        if line_comment:
            if char == "\n":
                line_comment = False
            else:
                result[index] = " "
        elif depth:
            if pair == "/-":
                result[index:index + 2] = "  "
                depth += 1
                index += 2
                continue
            if pair == "-/":
                result[index:index + 2] = "  "
                depth -= 1
                index += 2
                continue
            if char != "\n":
                result[index] = " "
        elif quoted:
            if char == "\\":
                result[index:index + 2] = "  "
                index += 2
                continue
            if char == '"':
                quoted = False
            if char != "\n":
                result[index] = " "
        elif pair in ("--", "/-"):
            line_comment = pair == "--"
            depth = int(pair == "/-")
            result[index:index + 2] = "  "
            index += 2
            continue
        elif char == '"':
            result[index] = " "
            quoted = True
        index += 1
    return "".join(result)


def occurrences(source, filename):
    if "maxHeartbeats" not in source:
        return []
    code = code_only(source)
    declarations = list(DECLARATION.finditer(code))
    result = []
    for option in OPTION.finditer(code):
        value = VALUE.match(code, option.end())
        line = code.count("\n", 0, option.start()) + 1
        if value is None:
            raise ValueError(f"{filename}:{line}: unrecognized maxHeartbeats value")
        limit = int(value[1].replace("_", ""))
        if 0 < limit <= CAP:
            continue
        scope = "-"
        # A command-scoped option belongs to the following declaration. An
        # indented option inside a proof belongs to its enclosing declaration.
        prefix = code[code.rfind("\n", 0, option.start()) + 1:option.start()]
        if prefix and not prefix.strip():
            preceding = [d for d in declarations if d.start() < option.start()]
            if preceding:
                scope = preceding[-1][1] or "<anonymous>"
        elif re.match(r"\s+in\b", code[value.end():]):
            following = next((d for d in declarations if d.start() >= value.end()), None)
            if following is not None:
                scope = following[1] or "<anonymous>"
        result.append((filename, scope, limit))
    return result


def scan(root):
    rows = []
    paths = []
    for directory, children, files in os.walk(root):
        children[:] = [child for child in children if child not in (".lake", ".git")]
        paths.extend(Path(directory) / file for file in files if file.endswith(".lean"))
    for path in sorted(paths):
        rows.extend(occurrences(path.read_text(), path.relative_to(root).as_posix()))
    return rows


def parse_baseline(source):
    rows = []
    for line in source.splitlines():
        if not line or line.startswith("#"):
            continue
        filename, declaration, value = line.split("\t")
        limit = int(value)
        if 0 < limit <= CAP:
            raise ValueError(f"{filename}: baseline must contain only limits above {CAP}")
        rows.append((filename, declaration, limit))
    return rows


def render(rows):
    return HEADER + "".join(f"{file}\t{decl}\t{value}\n" for file, decl, value in rows)


def increases(before, after):
    """Match ordered occurrences, permitting only deletions and reductions."""
    limits = defaultdict(list)
    for file, decl, value in before:
        limits[file, decl].append(value)
    positions = defaultdict(int)
    errors = []
    for file, decl, value in after:
        key = file, decl
        original = limits[key]
        index = positions[key]
        while index < len(original):
            ceiling = original[index]
            index += 1
            if ceiling == 0 or (value != 0 and value <= ceiling):
                break
        else:
            errors.append(f"{file} [{decl}]: new or increased maxHeartbeats {value}")
        positions[key] = index
    return errors


def previous_baseline(path):
    """Check baseline edits too, including edits already committed at HEAD."""
    root = subprocess.check_output(
        ["git", "rev-parse", "--show-toplevel"], cwd=HERE, text=True).strip()
    relative = path.relative_to(root).as_posix()

    def read(revision):
        result = subprocess.run(["git", "show", f"{revision}:{relative}"],
                                cwd=HERE, text=True, capture_output=True)
        return result.stdout if result.returncode == 0 else None

    committed = read("HEAD")
    if committed is None or committed != path.read_text():
        return committed
    changed = subprocess.check_output(
        ["git", "log", "-1", "--format=%H", "--", relative], cwd=root, text=True).strip()
    return read(f"{changed}^")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true", help="record reductions and removals")
    args = parser.parse_args()
    path = HERE / "heartbeat-baseline.tsv"
    try:
        baseline = parse_baseline(path.read_text())
        actual = scan(HERE / "lean")
        previous = previous_baseline(path)
        errors = increases(baseline, actual)
        if previous is not None:
            errors.extend(increases(parse_baseline(previous), baseline))
        if errors:
            raise ValueError("\n".join(errors))
        if args.update:
            path.write_text(render(actual))
        elif baseline != actual:
            raise ValueError("heartbeat debt decreased; run check-heartbeats.py --update "
                             "and commit heartbeat-baseline.tsv with the proof change")
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        print(f"check-heartbeats: {error}", file=sys.stderr)
        return 1
    print(f"Heartbeat ratchet: {len(actual)} options above {CAP} (0 means unlimited)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
