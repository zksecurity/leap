#!/usr/bin/env python3
"""snap-schema.py files REV | rev REV | published SCRATCH: the elab.bin schema (info.rs's SCHEMA, a fingerprint of the sources
of the snapshot's types) as hex. `files REV` lists the sources SCHEMA reads (paths in the repository); `rev REV`
computes SCHEMA of revision REV; `published` reads it from the four shared snapshots' elab.bin and simp.bin
(SCRATCH/snap/{mathlib,comppoly,compstark,aeneas}), printing `mixed` when they differ and `missing` when one
is missing."""
import re, struct, subprocess, sys
from pathlib import Path

# A submitted job runs a copy of bench/remote (remote-job's JOB/remote), whose checkout's repository JOB/repo names.
_here = Path(__file__).resolve().parent
repo = Path((_here.parent / 'repo').read_text().strip()) if (_here.parent / 'repo').is_file() else _here.parent.parent
MASK = (1 << 64) - 1


def show(rev, path):
    return subprocess.run(['git', '-C', str(repo), 'show', f'{rev}:{path}'], capture_output=True, check=True).stdout


def parts(rev):
    """(path, rotation) for each source SCHEMA reads, from its definition in info.rs."""
    line = next(l for l in show(rev, 'elab/src/info.rs').decode().splitlines() if l.startswith('const SCHEMA'))
    return [(f'elab/src/{p}', int(r or 0)) for p, r in re.findall(r'fnv\(include_bytes!\("([^"]+)"\)\)(?:\.rotate_left\((\d+)\))?', line)]


def fnv(b):
    h = 0xcbf29ce484222325
    for c in b:
        h = ((h ^ c) * 0x100000001b3) & MASK
    return h


def schema(rev):
    s = 0
    for path, r in parts(rev):
        h = fnv(show(rev, path))
        s ^= ((h << r) & MASK) | (h >> (64 - r)) if r else h
    return f'{s:016x}'


def published(scratch):
    seen = set()
    for p in ('mathlib', 'comppoly', 'compstark', 'aeneas'):
        for f in ('elab.bin', 'simp.bin'):
            path = scratch / 'snap' / p / f
            try:
                with path.open('rb') as stream:
                    header = stream.read(16)
            except FileNotFoundError:
                return 'missing'
            if len(header) != 16:
                return 'missing'
            seen.add(f'{struct.unpack("<QQ", header)[1]:016x}')
    return seen.pop() if len(seen) == 1 else 'mixed'


if sys.argv[1] == 'files':
    print('\n'.join(p for p, _ in parts(sys.argv[2])))
elif sys.argv[1] == 'rev':
    print(schema(sys.argv[2]))
else:
    print(published(Path(sys.argv[2])))
