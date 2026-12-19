#!/usr/bin/env python3
"""leap-rows.py STATE: the per-command heartbeats of a leap build run under LEAP_PROFILE_BUILD, from its state directory
(a workspace's .lake/leap), as TSV on stdout: module, k (the command's top-level index in the module, in parse order),
line, heartbeats, status (ok, tc-timeout, timeout or error), and the command's task policy: `sync` when every profile line
of it says `elab_async false` (its proofs and linters ran inside it, as on stock's side of the report), `async` when
every one says true, `mixed` otherwise.

The profile lines (`command profile: T begin|end MODULE:LINE:K ... heartbeats H ...`, the command's last end line with
`status S`) are in the build's log and its lanes' logs, which the build's log takes whole when the lanes end: every log
under STATE is read and a line seen twice counts once (each line carries its own clock). A command's heartbeats are the
sum over its begin/end pairs (a command a source command generates runs under the same key)."""
import re
import sys
from collections import defaultdict
from pathlib import Path

LINE = re.compile(r'^command profile: (\S+) (begin|end) (\S+):(\d+):(\d+) .*?\bheartbeats (\d+)\b.*? elab_async (true|false)(?: status (\S+))?$')

state = Path(sys.argv[1])
seen = set()
opened = defaultdict(list)
heartbeats = defaultdict(int)
status = {}
lines = {}
async_ = defaultdict(set)
for log in sorted(state.rglob('*.log')):
    for text in log.read_text(errors='replace').splitlines():
        if not text.startswith('command profile: ') or text in seen:
            continue
        seen.add(text)
        m = LINE.match(text)
        if not m:
            raise SystemExit(f'{log}: a profile line not understood: {text[:200]}')
        clock, phase, module, line, k, beats, elab_async, end = m.groups()
        key = (module, int(k))
        async_[key].add(elab_async)
        lines[key] = int(line)
        if phase == 'begin':
            opened[key].append((float(clock), int(beats)))
        else:
            # The begin it closes: the latest one before it (lines from several logs come in no common order).
            starts = sorted(opened[key])
            begin = max((s for s in starts if s[0] <= float(clock)), default=None)
            if begin is None:
                raise SystemExit(f'{log}: an end without a begin for {module}:{line}:{k}')
            opened[key].remove(begin)
            heartbeats[key] += int(beats) - begin[1]
            if end:
                status[key] = end
for key in sorted(heartbeats):
    policy = {frozenset({'false'}): 'sync', frozenset({'true'}): 'async'}.get(frozenset(async_[key]), 'mixed')
    print(f'{key[0]}\t{key[1]}\t{lines[key]}\t{heartbeats[key]}\t{status.get(key, "")}\t{policy}')
