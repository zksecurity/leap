#!/usr/bin/env python3
"""verdict.py OUT: the gate's verdict on the shards' results in OUT (gate.sh's), into OUT/verdict.json and
OUT/verdict.txt, exit status 0 when the gate passes. The gate passes only when nothing in its scope fails: every module
of Lean core (OUT/core: Init and Std, then Lean and Lake) built, compatible with stock and IR-compatible; every module
of each Mathlib shard and project (OUT/NAME/build, OUT/NAME/comparison: the cold `leap build`'s status and the
comparison's with stock) built, compatible and with stock's messages; every test of the Lean test suite stock passes (OUT/tests) passing;
every case of stock .olean reuse (OUT/stock-olean, with the core-tests shard) passing; a language-server session surviving an edit (OUT/lsp, the same shard's). A shard whose results are missing or cover less than its plan fails the gate too. The only exceptions are the recorded
deviations: bench/lean-tests/deviations.tsv for the Lean tests, bench/file-build/ir-deviations.tsv for Lean core's IR, and
bench/leap-build/message-deviations.tsv for the projects' messages (applied by compare-messages.py, whose rows this reads)."""
import json, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(REPO / 'bench/lean-tests'))


def rows(path):
    return [json.loads(line) for line in path.read_text().splitlines()] if path.is_file() else None


def first_line(text):
    return (text or '').strip().splitlines()[0][:240] if (text or '').strip() else ''


def core(out, failures):
    """Lean core: each part's statuses (shard-core-tests.sh's OUT/core/PART/status.jsonl) against its plan; an IR
    difference of a recorded IR deviation (bench/file-build/ir-deviations.tsv) is not a failure."""
    ir_deviations = dict(line.split('\t', 1) for line in (REPO / 'bench/file-build/ir-deviations.tsv').read_text().splitlines())
    for part in ('core', 'lean'):
        d = out / 'core' / part
        status = rows(d / 'status.jsonl')
        summary = json.loads((d / 'summary.json').read_text()) if (d / 'summary.json').is_file() else {}
        if status is None or not summary.get('complete'):
            failures.append(('core', part, 'did not complete: ' + ('no statuses' if status is None else
                             f"{summary.get('recorded')}/{summary.get('expected')} modules recorded")))
            continue
        for r in status:
            if r.get('status') != 'built':
                failures.append(('core', r['module'], f"{r.get('status')}: {first_line(r.get('reason'))}"))
            elif r.get('compatible') is not True:
                failures.append(('core', r['module'], 'incompatible: ' + first_line(r.get('firstDifference'))))
            elif r.get('irCompatible') is False and r['module'] not in ir_deviations:
                failures.append(('core', r['module'], 'IR differs: ' + first_line(str(r.get('irDifference')))))


def cold(out, name, failures):
    """A cold `leap build` shard (Mathlib's or a project's): its build's audit (OUT/NAME/build/summary.json, its counts
    and coverage), its executables' checks against stock's outputs (OUT/NAME/build/exe-checks.jsonl), and its
    comparison with stock (OUT/NAME/comparison/status.jsonl, and messages.jsonl: each module's
    errors, warnings and infos)."""
    d = out / name
    summary = json.loads((d / 'build/summary.json').read_text()) if (d / 'build/summary.json').is_file() else None
    if summary is None:
        failures.append((name, '', 'no build summary'))
        return
    coverage = summary.get('coverage', {})
    if coverage.get('recorded') != coverage.get('planned') or coverage.get('missing_rows'):
        failures.append((name, '', f"{coverage.get('recorded')}/{coverage.get('planned')} modules recorded"))
    if summary.get('cached'):
        failures.append((name, '', f"{summary['cached']} modules came from a cache"))
    for root in summary.get('roots', []):
        failures.append((name, root['module'], f"failed ({root.get('stage')}), blocking {root.get('blocks')}: {first_line(root.get('reason'))}"))
    for r in rows(d / 'build/exe-checks.jsonl') or []:
        if not r['same']:
            failures.append((name, f"{r['exe']} {r['input']}", f"leap exe printed {r['actual']!r}, stock {r['expected']!r}"))
    compared = rows(d / 'comparison/status.jsonl')
    if compared is None:
        failures.append((name, '', 'no comparison with stock'))
        return
    for r in compared:
        if r.get('compatible') is not True:
            failures.append((name, r['module'], 'incompatible: ' + first_line(r.get('firstDifference'))))
    messages = rows(d / 'comparison/messages.jsonl')
    if messages is None:
        failures.append((name, '', 'no comparison of messages with stock'))
        return
    for r in messages:
        if r.get('messagesCompatible') is not True:
            failures.append((name, r['module'], 'messages differ: ' + first_line(str(r.get('firstMessageDifference')))))


def verus(out, failures):
    """The kernel's Verus gate (shard-verus.sh's OUT/verus/verus.json): every check passed on unchanged inputs."""
    path = out / 'verus/verus.json'
    if not path.is_file():
        failures.append(('verus', '', 'no Verus results (see verus/check_formal.log)'))
        return
    record = json.loads(path.read_text())
    if not record.get('inputs_unchanged'):
        failures.append(('verus', '', 'its inputs changed while it ran'))
    for r in record.get('results', []):
        if not r.get('passed'):
            failures.append(('verus', r.get('case', ''), f"failed (exit {r.get('exit_code')}, {r.get('log')})"))


STOCK_OLEAN_CASES = ['convert', 'edit', 'no-olean', 'mix-taken', 'mix-run', 'mix-made', 'mix-specialised', 'mix-chain', 'overwritten', 'truncated', 'foreign', 'fault-read', 'fault-decode', 'fault-records',
                     'fault-install', 'mathlib', 'lsp-never', 'lsp-always']


def stock_olean(out, failures):
    """The cases of stock .olean reuse (bench/gate/stock-olean.sh's OUT/stock-olean/results.jsonl): each present and
    passing."""
    results = {r['case']: r for r in rows(out / 'stock-olean/results.jsonl') or []}
    for case in STOCK_OLEAN_CASES:
        r = results.get(case)
        if r is None:
            failures.append(('stock-olean', case, 'no result (see stock-olean.log)'))
        elif not r['pass']:
            failures.append(('stock-olean', case, first_line(r.get('detail'))))


def checkpoints(out, failures):
    """The elaborator's checkpoints test binary (bench/gate/checkpoints.sh's OUT/checkpoints/result.json):
    must build and run to completion without crashing."""
    path = out / 'checkpoints/result.json'
    if not path.is_file():
        failures.append(('checkpoints', '', 'no result (see checkpoints.log)'))
        return
    r = json.loads(path.read_text())
    if not r.get('completed') or r.get('passed', 0) == 0:
        failures.append(('checkpoints', '', first_line(r.get('detail')) or 'did not complete'))


def lsp(out, failures):
    """The language-server session (bench/lsp/session.py's OUT/lsp/lsp.json): present and passing."""
    path = out / 'lsp/lsp.json'
    if not path.is_file():
        failures.append(('lsp', 'session', 'no result (see lsp.log)'))
        return
    r = json.loads(path.read_text())
    if not r.get('pass'):
        failures.append(('lsp', 'session', first_line(r.get('detail'))))


def tests(out, failures):
    """The CI's Lean tests (tests.txt): each one's row (run.py's OUT/tests/ours-K.jsonl), all of them present."""
    import run
    deviations = dict(line.split('\t', 1) for line in (REPO / 'bench/lean-tests/deviations.tsv').read_text().splitlines())
    # The tests the run was asked to run: the nightly's (OUT/tests.txt), or the CI's selection.
    files = ((out / 'tests.txt') if (out / 'tests.txt').is_file() else HERE / 'tests.txt').read_text().split()
    targets = {run.target_rel(t) for k in (0, 1) for t in run.shard_targets(run.PREP, k, 2, files)}
    if len(targets) != len(set(files)):
        failures.append(('tests', '', f"{len(set(files)) - len(targets)} of the {len(set(files))} listed tests are no test stock passes"))
    for k in (0, 1):
        ours = rows(out / 'tests' / f'ours-{k}.jsonl')
        expected = len(run.shard_targets(run.PREP, k, 2, files))
        if ours is None or len(ours) != expected:
            failures.append(('tests', f'shard {k}', f"{0 if ours is None else len(ours)}/{expected} tests recorded"))
            continue
        for r in ours:
            test = run.test_rel(r['dir'], r['name'])
            if not r['pass'] and test not in deviations:
                failures.append(('tests', test, f"{r.get('status')}: {first_line(r.get('reason'))}"))


def main():
    out = Path(sys.argv[1])
    failures = []
    # The shards the run started (gate.sh's or nightly.sh's OUT/shards.txt: name, exit status, seconds, cold or warm), each judged
    # whatever it left: one that ended with no results, or not at all, fails.
    shards = [line.split() for line in (out / 'shards.txt').read_text().splitlines()] if (out / 'shards.txt').is_file() else []
    if not shards:
        failures.append(('gate', '', 'no shard ended (shards.txt)'))
    for name, status, *_ in shards:
        if status != '0':
            failures.append((name, '', f'the shard exited {status} (see {name}.log)'))
        if name.startswith('mathlib'):
            cold(out, name, failures)
        if name == 'verus':
            verus(out, failures)
    core(out, failures)
    tests(out, failures)
    if any(name == 'core-tests' for name, *_ in shards):
        stock_olean(out, failures)
        checkpoints(out, failures)
        lsp(out, failures)
    verdict = {'pass': not failures, 'revision': (out / 'revision').read_text().strip(),
               'failures': [{'part': p, 'item': i, 'first': f} for p, i, f in failures]}
    (out / 'verdict.json').write_text(json.dumps(verdict, indent=1) + '\n')
    lines = [f"gate {'PASSES' if not failures else 'FAILS'} at {verdict['revision'][:12]}: {len(failures)} failures"]
    lines += [f'  {p} {i}: {f}' for p, i, f in failures]
    (out / 'verdict.txt').write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines[:60]))
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()
