"""The pass set of validation output OUT (validate.sh's layout, or a part of it).

passes(out) returns the passing items, one string each: `term NAME` (a term-elab line the gate accepts),
`verification PROJECT NAME` (a verification line that elaborates and that the gate accepts), `built PROJECT MODULE` (a
module built on own imports), `compatible PROJECT MODULE` (one of those, compatible with stock's), `rc-check PROJECT`
(the rc-check part's build of the project ended without a report; `rc-check-interp PROJECT` the same interpreted, `heap-check PROJECT` with lean-rt's heap-check)
`interp ITEM` (the interp part's native and
interpreted outputs of ITEM, verification or files, are the same), `fixture TEST` (a test of the fixtures part that
passed), `leap-build smoke` (leap built and ran the tiny workspace of bench/leap-build), `selfhost toolchain` (the toolchain leap builds itself built), `selfhost test DIR/NAME` (a Lean-test sample test
that passes over it) and `selfhost core MODULE` (a Lean core guard module compatible on own imports over it), and the
headline numbers of the parts present. `passes.py OUT` prints the items."""
import json, os, sys
from pathlib import Path


def check_builds(d):
    """The projects a check part's directory D has a build log of: its PROJECT.log files, not the part's build.log nor a
    native library's PROJECT.native.log (file_build's)."""
    return sorted(p.stem for p in d.glob('*.log') if p.stem != 'build' and not p.stem.endswith('.native'))


def lines(p):
    return [json.loads(l) for l in p.read_text().splitlines()] if p.exists() else []


def passes(out):
    out = Path(out)
    items, heads = set(), []
    if (out / 'term/gate.jsonl').exists():
        corpus = [json.loads(l)['name'] for l in open(os.path.expanduser('~/code/leap-scratch/term-elab/run2/corpus.jsonl'))]
        gate = {g['index']: g['pass'] for g in lines(out / 'term/gate.jsonl')}
        term = {'.'.join(map(str, corpus[i])) for i, ok in gate.items() if ok}
        items |= {f'term {n}' for n in term}
        heads.append(f'term-elab: {len(term)}/{len(corpus)}')
    v, n = 0, 0
    for part in ('term', 'tac'):
        for d in sorted((out / 'verification' / part).glob('*')):
            c = lines(d / 'corpus.jsonl')
            g = {r['index']: r['pass'] for r in lines(d / 'gate.jsonl')}
            e = {r['index']: r['ok'] for r in lines(d / 'elab.jsonl')}
            ok = {'.'.join(map(str, c[i]['name'])) for i in g if g[i] and e.get(i)}
            items |= {f'verification {d.name} {x}' for x in ok}
            v, n = v + len(ok), n + len(c)
    if n:
        heads.append(f'verification: {v}/{n}')
    for d in sorted(p for p in (out / 'files').glob('*') if p.is_dir()):
        # A module whose native code swallowed a runtime exception (`runtimeSwallowed`) does not count as built.
        rows = [r for r in lines(d / 'status.jsonl') if r['status'] == 'built' and not r['onStandIns'] and not r.get('runtimeSwallowed')]
        for r in rows:
            items.add(f'built {d.name} {r["module"]}')
            if r['compatible']:
                items.add(f'compatible {d.name} {r["module"]}')
        heads.append(f'{d.name}: {len(rows)} built on own imports, {sum(r["compatible"] for r in rows)} compatible')
    for kind in ('rc-check', 'rc-check-interp', 'heap-check'):
        rc = check_builds(out / kind)
        if rc:
            clean = [p for p in rc if not (out / kind / f'{p}.report').exists()
                     and any(l.startswith('file build: ') for l in (out / kind / f'{p}.log').read_text().splitlines())]
            items |= {f'{kind} {p}' for p in clean}
            heads.append(f'{kind}: {len(clean)}/{len(rc)} clean' + ''.join(f', {p} reported' for p in rc if p not in clean))
    if (out / 'interp').is_dir():
        same = [x for x in ('verification', 'files') if not (out / 'interp' / f'{x}.report').exists()]
        items |= {f'interp {x}' for x in same}
        heads.append(f'interp: native and interpreted outputs the same in {len(same)}/2'
                     + ''.join(f', {x} differ' for x in ('verification', 'files') if x not in same))
    fixtures = out / 'fixtures'
    if fixtures.is_dir():
        rows = lines(fixtures / 'results.jsonl')
        passed = [r['test'] for r in rows if r['pass']]
        items |= {f'fixture {t}' for t in passed}
        heads.append(f'fixtures: {len(passed)}/{len(rows)} pass'
                     + (', the suite did not build' if (fixtures / 'build.report').exists() else ''))
    smoke = out / 'leap-build'
    if smoke.is_dir():
        ok = not (smoke / 'smoke.report').exists()
        items |= {'leap-build smoke'} if ok else set()
        heads.append(f'leap-build: the smoke {"passes" if ok else "fails"}')
    selfhost = out / 'selfhost'
    if selfhost.is_dir():
        if (selfhost / 'report').exists():
            heads.append(f'selfhost: {(selfhost / "report").read_text().strip()}')
        else:
            items.add('selfhost toolchain')
            tests = lines(selfhost / 'tests/ours-0.jsonl')
            passed = [r for r in tests if r.get('pass')]
            items |= {f'selfhost test {r["dir"]}/{r["name"]}' for r in passed}
            core = lines(selfhost / 'core/build/status.jsonl')
            ok = [r for r in core if r['status'] == 'built' and r.get('compatible') is True and not r.get('onStandIns')]
            items |= {f'selfhost core {r["module"]}' for r in ok}
            heads.append(f'selfhost: Lean tests {len(passed)}/{len(tests)} pass, core {len(ok)}/{len(core)} compatible on own imports')
    return items, heads


if __name__ == '__main__':
    print(''.join(f'{p}\n' for p in sorted(passes(sys.argv[1])[0])), end='')
