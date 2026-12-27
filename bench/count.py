#!/usr/bin/env python3
"""count.py BASE CANDIDATE CMD...: the user-mode instructions CMD takes with each of two leap-elab binaries, `{}` in CMD
standing for the binary, and their difference. The binaries are bench/measure-build.sh's (TARGET/measure/leap-elab); two
that were built another way, or not alike, are refused (comparison.py). CMD runs once with each unscored, which leaves both
the same caches, then in the order base, candidate, candidate, base. A difference no larger than what two runs of one binary
differ by is none. CMD must do the same work every time it runs."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import comparison

SIDES = ('base', 'candidate')


def count(command):
    """The user-mode instructions of COMMAND and every process it starts."""
    with tempfile.NamedTemporaryFile('r') as out:
        r = subprocess.run(['perf', 'stat', '-x,', '-e', 'instructions:u', '-o', out.name, '--', *command],
                           stdout=subprocess.DEVNULL, env=os.environ | {'LC_ALL': 'C'})
        if r.returncode != 0:
            sys.exit(f'count.py: exit {r.returncode}: {" ".join(command)}')
        value, *_, share, _, _ = next(l for l in out if 'instructions:u' in l).split(',')
    if not value.isdigit() or float(share) < 100:
        sys.exit(f'count.py: no whole count of instructions:u ({value}, counted {share}% of the time)')
    return int(value)


def judged(counts):
    """The difference of the candidate's mean count from the base's and the noise, the most that two runs of one binary
    differ by, both in percent of the base's."""
    base, candidate = (sum(counts[s]) / len(counts[s]) for s in SIDES)
    return 100 * (candidate - base) / base, max(100 * (max(c) - min(c)) / base for c in counts.values())


def main(binaries, command):
    records = {s: comparison.build(b) for s, b in zip(SIDES, binaries)}
    if why := comparison.unlike(*({'build': comparison.recipe(r)} for r in records.values())):
        sys.exit(f'count.py: these builds do not compare: {why} (build both with bench/measure-build.sh)')
    counts = {s: [] for s in SIDES}
    for i, side in enumerate(('base', 'candidate', 'base', 'candidate', 'candidate', 'base')):
        n = count([a.replace('{}', str(Path(binaries[SIDES.index(side)]).resolve())) for a in command])
        if i >= len(SIDES):
            counts[side].append(n)
    for side in SIDES:
        r = records[side]
        print(f'{side:9s} {r["commit"][:12]}{" with changes" if r["changed"] else ""}, {f"trained at {r['training'][:12]}" if r["training"] else r["recipe"]["training"]}: '
              + ' '.join(f'{n / 1e9:.3f}' for n in counts[side]) + ' G instructions')
    change, noise = judged(counts)
    print(f'difference {change:+.2f}%, two runs of one binary differ by {noise:.2f}%' + (': none' if abs(change) <= noise else ''))


if __name__ == '__main__':
    if len(sys.argv) < 4 or not any('{}' in a for a in sys.argv[3:]):
        sys.exit(__doc__)
    main(sys.argv[1:3], sys.argv[3:])
