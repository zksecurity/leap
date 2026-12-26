#!/usr/bin/env python3
"""score.py CPUS OUT PROJECT...: the breadth screen's rows (screen.sh), into OUT/screen.json and
OUT/screen.md: the width and the CPUs the builds ran on (CPUS), per project the walls in run order (A B B A), each arm's mean user instructions and cycles,
the modules each build rebuilt, and the verdict against the pairs' spread (faster when B's slower build beats A's
faster one, slower in the reverse, inconclusive otherwise; invalid when a build failed, rebuilt 0 modules, or rebuilt
different module counts); and the count of projects faster. Stock's once-per-pin time on the same CPUs
(breadth/stock/PROJECT-PIN-wW.json in the shared data) for context."""
import json, statistics, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import window

ORDER = [('a', 1), ('b', 1), ('b', 2), ('a', 2)]


def stock_path(stock_dir, project, pin, width):
    p = stock_dir / f'{project}-{pin[:12]}-w{width}.json'
    if p.exists():
        return p
    if width == 8:
        legacy = stock_dir / f'{project}-{pin[:12]}.json'
        if legacy.exists():
            return legacy
    return None


def score_screen(out, projects, cpus, stock_dir=None):
    out = Path(out)
    sdir = Path(stock_dir) if stock_dir is not None else Path.home() / 'code/leap-scratch/breadth/stock'
    width = len(window.parse_cpus(cpus))

    def row(p):
        builds = {}
        for arm, n in ORDER:
            d = out / f'{arm}-{p}'
            w = json.loads((d / f'window-{n}.json').read_text()) if (d / f'window-{n}.json').exists() else None
            built = int((d / f'built-{n}').read_text().strip() or 0) if (d / f'built-{n}').exists() else 0
            builds[(arm, n)] = {'wall': w and w['wallSeconds'], 'exit': w and w['exit'], 'built': built,
                                'instructions': w and w['counters'].get('instructions:u', {}).get('count'),
                                'cycles': w and w['counters'].get('cycles:u', {}).get('count')}
        walls = {arm: [builds[(arm, n)]['wall'] for n in (1, 2)] for arm in 'ab'}
        valid = (all(b['exit'] == 0 and b['wall'] and b['built'] > 0 for b in builds.values())
                 and len({b['built'] for b in builds.values()}) == 1)
        if not valid:
            verdict = 'invalid'
        elif max(walls['b']) < min(walls['a']):
            verdict = 'faster'
        elif max(walls['a']) < min(walls['b']):
            verdict = 'slower'
        else:
            verdict = 'inconclusive'
        mean = lambda arm, k: statistics.mean(builds[(arm, n)][k] for n in (1, 2)) if all(builds[(arm, n)][k] for n in (1, 2)) else None
        inputs = out / f'a-{p}' / 'inputs.txt'
        pin = next((l.split()[1] for l in inputs.read_text().splitlines() if l.startswith('Mathlib ')), 'none') if inputs.exists() else 'none'
        sp = stock_path(sdir, p, pin, width)
        stock_val = None
        if sp is not None:
            sd = json.loads(sp.read_text())
            # Of the very cores of this screen: others may have another cache. A record that names none is of the first ones.
            if window.parse_cpus(sd.get('cpus') or f"0-{int(sd.get('width', 8)) - 1}") == window.parse_cpus(cpus):
                stock_val = sd.get('wall')
        return {'project': p, 'order': ['A1', 'B1', 'B2', 'A2'], 'walls': [builds[k]['wall'] for k in ORDER],
                'built': builds[('a', 1)]['built'], 'verdict': verdict,
                'instructions': {arm: mean(arm, 'instructions') for arm in 'ab'}, 'cycles': {arm: mean(arm, 'cycles') for arm in 'ab'},
                'stock': stock_val}

    rows = [row(p) for p in projects]
    return {'arms': (out / 'arms.txt').read_text().strip(), 'width': width, 'cpus': cpus,
            'rows': rows, 'faster': sum(r['verdict'] == 'faster' for r in rows)}


def markdown(result):
    f = lambda x, d=0: '–' if x is None else f'{x:.{d}f}'
    g = lambda x: '–' if x is None else f'{x / 1e9:.0f} G'
    rows = result['rows']
    lines = [f'# Breadth screen ({result["width"]} cores, CPUs {result["cpus"]}): {result["arms"]}', '',
             f'{result["faster"]} of {len(rows)} projects faster.', '',
             '| project | modules | walls A1 B1 B2 A2 (s) | instructions A / B | cycles A / B | stock (context) | verdict |',
             '| --- | ---: | --- | --- | --- | ---: | --- |']
    for r in rows:
        lines.append(f'| {r["project"]} | {r["built"]} | {" ".join(f(w, 1) for w in r["walls"])} | {g(r["instructions"]["a"])} / {g(r["instructions"]["b"])} '
                     f'| {g(r["cycles"]["a"])} / {g(r["cycles"]["b"])} | {f(r["stock"], 1)} | {r["verdict"]} |')
    return '\n'.join(lines) + '\n'


def main():
    cpus, out, projects = sys.argv[1], Path(sys.argv[2]), sys.argv[3:]
    result = score_screen(out, projects, cpus)
    (out / 'screen.json').write_text(json.dumps(result, indent=1) + '\n')
    md = markdown(result)
    (out / 'screen.md').write_text(md)
    print(md, end='')


if __name__ == '__main__':
    main()
