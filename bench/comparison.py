#!/usr/bin/env python3
"""Whether two measurements of leap compare: only leap's sources may differ between them. The nightly's milestone
(gate/verdict.py), validation and its bisection (performance.py) and counts by hand (count.py) all ask here before they
turn two measurements into a difference, and one that does not compare gives no number, only the reason.

A measurement's conditions are {name: value}: how leap was built (recipe) and whatever else moves its numbers, such as the
machine, the lanes and the harness. bench/measure-build.sh leaves build.json beside the binaries it makes: their digests, the
commit, the compiler and PGO training (both the commit's own), and the recipe, which is the harness's. A binary made another
way has no recipe, so it compares with nothing.

comparison.py BEFORE AFTER: exits 1 with the reason unless the two leap-elab binaries were built alike."""
import hashlib
import json
from pathlib import Path
import sys


def build(binary):
    """The build.json beside BINARY when it is BINARY's, or None."""
    path = Path(binary).parent / 'build.json'
    if not path.is_file():
        return None
    record = json.loads(path.read_text())
    digest = hashlib.sha256(Path(binary).read_bytes()).hexdigest()
    return record if record['binaries'].get(Path(binary).name) == digest else None


def recipe(record):
    """How a build of the RECORD (build.json's) was made, as a condition: None without one."""
    return ' '.join(f'{k}={v}' for k, v in sorted(record['recipe'].items())) if record else None


def unlike(before, after):
    """Why measurements under the conditions BEFORE and AFTER do not compare, or None when they do. A condition that
    either does not know (None) is no agreement."""
    for name in dict.fromkeys([*before, *after]):
        a, b = before.get(name), after.get(name)
        if a is None or b is None:
            return f'{name} unknown {"on both sides" if a is b else "before" if a is None else "after"}'
        if a != b:
            return f'{name} differs: {a} before, {b} after'
    return None


if __name__ == '__main__':
    why = unlike(*({'build': recipe(build(b))} for b in sys.argv[1:]))
    if why:
        sys.exit(f'{" and ".join(sys.argv[1:])} do not compare: {why} (build both with bench/measure-build.sh)')
