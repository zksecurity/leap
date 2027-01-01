#!/usr/bin/env python3
"""Whether two measurements of leap compare: only leap's sources may differ between them. The nightly's milestone
(gate/verdict.py), validation and its bisection (performance.py) and counts by hand (count.py) all ask here before they
turn two measurements into a difference, and one that does not compare gives no number, only the reason.

A measurement's conditions are {name: value}: how leap was built (recipe) and whatever else moves its numbers, such as the
machine, the lanes and the harness. bench/measure-build.sh leaves build.json beside the binaries it makes: their digests, the
commit, the compiler and PGO training (both the commit's own), and the recipe, which is the harness's. A binary made another
way has no recipe, so it compares with nothing.

comparison.py check BEFORE AFTER: exits 1 with the reason unless the two leap-elab binaries were built alike.
comparison.py part BINARY TREE DIR: DIR/conditions.json, those of the file build in DIR that validate-part.sh, beside this
script, just made with BINARY, the build of the checkout TREE. They stay with the build's results wherever those are copied."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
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
    either does not know (None) is no agreement, and neither is a measurement without conditions ({})."""
    if not before or not after:
        return f'no record of how it was measured {"on both sides" if before == after else "after" if before else "before"}'
    for name in dict.fromkeys([*before, *after]):
        a, b = before.get(name), after.get(name)
        if a is None or b is None:
            return f'{name} unknown {"on both sides" if a is b else "before" if a is None else "after"}'
        if a != b:
            return f'{name} differs: {a} before, {b} after'
    return None


# What measures a part of validation, beside this script.
SCRIPTS = ('validate-part.sh', 'validate-builds.sh', 'sampled.sh', 'caller_slice.py', 'cgroup-anon-peak.py', 'window.py')


def modules(directory):
    """The modules of the file build in DIRECTORY, as a condition."""
    status = directory / 'status.jsonl'
    names = sorted(json.loads(line)['module'] for line in status.read_text().splitlines()) if status.is_file() else []
    return f'{len(names)} ({hashlib.sha256(" ".join(names).encode()).hexdigest()[:12]})' if names else None


def part(binary, tree, directory):
    """The conditions of the file build in DIRECTORY, just made here by BINARY; its build is known only when it is that of
    TREE's commit."""
    here = Path(__file__).resolve().parent
    run = lambda *a: subprocess.run([str(x) for x in a], check=True, capture_output=True, text=True).stdout.strip()
    record = build(binary)
    memory = int(next(l for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemTotal:')).split()[1])
    return {'build': recipe(record) if record and record['commit'] == run('git', '-C', tree, 'rev-parse', 'HEAD') else None,
            'scripts': hashlib.sha256(b''.join((here / s).read_bytes() for s in SCRIPTS)).hexdigest()[:12],
            'CPU model': run(here / 'cpu-id.sh'), 'cores': os.cpu_count(), 'GiB of memory': round(memory / (1 << 20)),
            'kernel': os.uname().release, 'CPUs': os.environ.get('BENCH_CPUS') or '0-7',
            'lanes': os.environ.get('LEAP_BUILD_LANES') or "leap's choice", 'modules': modules(directory)}


def conditions(directory):
    """The conditions of the file build whose results are in DIRECTORY, {} without a record."""
    path = directory / 'conditions.json'
    return json.loads(path.read_text()) if path.is_file() else {}


if __name__ == '__main__':
    what, *given = sys.argv[1:]
    if what == 'part':
        binary, tree, directory = map(Path, given)
        (directory / 'conditions.json').write_text(json.dumps(part(binary, tree, directory), indent=1) + '\n')
    else:
        why = unlike(*({'build': recipe(build(b))} for b in given))
        if why:
            sys.exit(f'{" and ".join(given)} do not compare: {why} (build both with bench/measure-build.sh)')
