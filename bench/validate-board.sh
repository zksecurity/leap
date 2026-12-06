#!/usr/bin/env bash
# validate-board.sh OUT: the boards of validate.sh's parts in OUT (term-board.txt, verif-board.txt, file-board.md,
# standin-causes.txt), and passes.txt (passes.py): the passing term and verification lines and the modules built on
# own imports and compatible with stock; each part's numbers are against stock's baseline for the processor it ran on
# (cpus.txt). Compares passes.txt with the previous run's (beside OUT, at the closest ancestor of OUT's revision, named
# in OUT/previous), writes the items it lost to OUT/newly-failing.txt (an rc-check, interp or fixture item followed by
# its report, indented; an rc-check, rc-check-interp or heap-check report is new unless the previous run reported on that
# project too, a fixture test that fails is new when the previous run did not run it, and one this revision no longer has
# is gone, not lost; a test bench/fixtures-known.txt records as a known failure is named, not counted) and, when the previous run read another generation of the shared data, OUT/generation-changed.txt, and
# prints the changes and the headline numbers. Removes the bulky outputs; the term and verification gates'
# gate.jsonl (each line's verdict and reason) and elab.jsonl (its instructions), each verification part's corpus.jsonl
# (the lines the gate's indices name, which passes.py reads again later) and each project's file-build
# status.jsonl, memory.json, per-process memory-samples.jsonl and trace.jsonl stay.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
out=$(cd "$1" && pwd)
s=${SCRATCH:-$HOME/code/leap-scratch}
# Parts that did not complete (remote/validate.sh lists the parts and the complete ones): every board says so first.
missing=
if [ -e "$out/parts.txt" ]; then
  missing=$(grep -vxF -f <(cat "$out/complete.txt" 2>/dev/null; echo) "$out/parts.txt" | tr '\n' ' ' | sed 's/ $//' || true)
fi
header() { [ -z "$missing" ] || echo "INCOMPLETE: parts $missing did not complete; their numbers are left out"; }
# Stock's baselines for each part's processor (cpus.txt: a part on the host, or on a Boat VM): the Boat ones in their
# usual places, the host's (Zen 2) beside them as *.zen2.old. OUT/.baselines holds the views the boards read.
# A run without cpus.txt (bench/validate.sh) ran its parts where its board runs: on the host if this is the host.
on_host() {
  if [ -e "$out/cpus.txt" ]; then grep -q "^$1 .*, host$" "$out/cpus.txt"; else [ "$(id -un)" = agent ]; fi
}
b=$out/.baselines
rm -rf "$b"
mkdir -p "$b/term" "$b/files"
ln -s "$s/term-elab/run2/corpus.jsonl" "$b/term/corpus.jsonl"
if on_host term; then ln -s "$s/term-elab/run2/baseline.jsonl.zen2.old" "$b/term/baseline.jsonl"; else ln -s "$s/term-elab/run2/baseline.jsonl" "$b/term/baseline.jsonl"; fi
python3 - "$s/verif-elab/corpus.jsonl" "$s/verif-elab/baseline.jsonl" "$s/verif-elab/baseline.jsonl.zen2.old" \
  "$(for p in comppoly compstark aeneas; do on_host "verification-$p" && echo -n "$p "; done)" > "$b/verif.jsonl" <<'PY'
import json, sys
corpus, boat, zen2, hosted = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4].split()
for c, x, y in zip(open(corpus), open(boat), open(zen2)):
    sys.stdout.write(y if json.loads(c)['project'] in hosted else x)
PY
for p in comppoly compstark aeneas; do
  if on_host "files-$p"; then ln -s "$s/baseline-run/out.zen2/$p" "$b/files/$p"; else ln -s "$s/baseline-run/out/$p" "$b/files/$p"; fi
done
{ header; python3 "$repo/elab/score.py" "$out/term" "$b/term/corpus.jsonl"; } > "$out/term-board.txt" 2>&1 || true
{ header; cat "$out"/verification-*.log | grep -E '^(term|tac) [a-z]+: ' || true
  python3 "$repo/elab/verif.py" "$out/verification" "$b/verif.jsonl"; } > "$out/verif-board.txt" 2>&1 || true
{ header; python3 "$repo/bench/file-build/board.py" "$out/files" "$b/files"; } > "$out/file-board.md" 2>&1 || true
python3 "$repo/bench/file-build/standin_causes.py" "$out/files" > "$out/standin-causes.txt" 2>&1 || true

python3 - "$out" "$repo" "$missing" <<'EOF'
import json, re, subprocess, sys
from pathlib import Path
out, repo, missing = Path(sys.argv[1]), sys.argv[2], sys.argv[3].split()
# The items of parts that did not complete are on neither side of the comparison.
def of_missing(item):
    kind, rest = item.split(' ', 1)
    project = rest.split(' ', 1)[0]
    return (kind == 'term' and 'term' in missing) or (kind == 'verification' and f'verification-{project}' in missing) or \
        (kind in ('built', 'compatible') and f'files-{project}' in missing) or \
        (kind in ('rc-check', 'rc-check-interp', 'heap-check', 'interp', 'leap-build') and kind in missing) or \
        (kind == 'fixture' and 'fixtures' in missing) or (kind == 'selfhost' and 'selfhost' in missing)
sys.dont_write_bytecode = True
sys.path.insert(0, f'{repo}/bench')
from passes import check_builds, passes
from dataclasses import replace
from performance import (MEMORY_HISTORY, PROJECT_MEMORY, comparable_projects, cpu_settings, full_changes, full_projects,
                         memory_baseline, project_changes, regression, stock_costs)
items, heads = passes(out)
(out / 'passes.txt.tmp').write_text(''.join(f'{p}\n' for p in sorted(items)))
# The previous run: of the other runs beside OUT, the one at the closest ancestor of OUT's revision (validations can
# finish out of order).
rev = (out / 'revision').read_text().strip()
def git(*a):
    return subprocess.run(['git', '-C', repo, *a], capture_output=True, text=True)
def depth(p):
    r = (p / 'revision').read_text().strip()
    if git('merge-base', '--is-ancestor', r, rev).returncode != 0:
        return None
    return int(git('rev-list', '--count', r).stdout), (p / 'passes.txt').stat().st_mtime
runs = [(d, p) for p in out.parent.iterdir() if p != out and (p / 'passes.txt').exists() and (p / 'revision').exists()
        for d in [depth(p)] if d is not None]
if runs:
    prev = max(runs, key=lambda x: x[0])[1]
    before = {x for x in (prev / 'passes.txt').read_text().splitlines() if not of_missing(x)}
    # An rc-check report is new unless the previous run reported on that project too.
    for kind in ('rc-check', 'rc-check-interp', 'heap-check'):
        if kind not in missing:
            reported = {r.stem for r in (prev / kind).glob('*.report')}
            before |= {f'{kind} {p}' for p in check_builds(out / kind) if p not in reported}
    # A fixture test the previous run did not run (a new test, or the previous run had no fixtures part) and that fails
    # here is newly failing too.
    if 'fixtures' not in missing:
        tests = lambda d: [json.loads(l) for l in (d / 'fixtures' / 'results.jsonl').read_text().splitlines()] \
            if (d / 'fixtures' / 'results.jsonl').exists() else []
        ran = {r['test'] for r in tests(prev)}
        before |= {f'fixture {r["test"]}' for r in tests(out) if r['test'] not in ran}
        # A test this revision no longer has (the fixtures part's list of its tests) was removed, not lost.
        listed = out / 'fixtures' / 'tests.txt'
        if listed.exists() and listed.stat().st_size:
            have = set(listed.read_text().split())
            before = {x for x in before if not x.startswith('fixture ') or x[len('fixture '):] in have}
            # A listed test without a result did not run (its binary did not start, the part ran out of time): it is
            # not run, not lost.
            ran_here = {r['test'] for r in tests(out)}
            not_run = have - ran_here
            before = {x for x in before if not x.startswith('fixture ') or x[len('fixture '):] not in not_run}
            if not_run:
                print(f'fixtures: {len(not_run)} listed tests did not run (not counted as failing)')
    # The selfhost part's Lean-test sample follows the latest daily Lean-test run, and its core modules the guard set: a
    # sample test or core module this run did not run is not lost (when the toolchain did not build, none ran, and all
    # are).
    for kind, rows, key in (('selfhost test', 'tests/ours-0.jsonl', lambda r: f'{r["dir"]}/{r["name"]}'),
                            ('selfhost core', 'core/build/status.jsonl', lambda r: r['module'])):
        path = out / 'selfhost' / rows
        if 'selfhost' not in missing and path.exists():
            ran = {f'{kind} {key(r)}' for r in map(json.loads, path.read_text().splitlines())}
            before = {x for x in before if not x.startswith(kind + ' ') or x in ran}
    def report(item):
        kind, rest = item.split(' ', 1)
        if kind == 'fixture':
            r = next((r for r in (out / 'fixtures' / f'{rest}.report', out / 'fixtures' / 'build.report') if r.exists()), None)
            return ''.join(f'    {l}\n' for l in r.read_text().splitlines()) if r else ''
        r = out / kind / f'{rest}.report'
        return ''.join(f'    {l}\n' for l in r.read_text().splitlines()) if kind in ('rc-check', 'rc-check-interp', 'heap-check', 'interp', 'leap-build') and r.exists() else ''
    if missing:
        print(f'INCOMPLETE: parts {" ".join(missing)} did not complete; the comparison leaves their items out')
    (out / 'previous').write_text(f'{prev.name}\n')
    projects = {p for p in comparable_projects(prev, out) if f'perf-{p}' not in missing}
    costs = stock_costs(repo, (prev / 'revision').read_text().strip(), rev)
    performance = {c.item: c.report() for c in project_changes(prev / 'performance', out / 'performance', projects, costs)
                   if regression(c)}
    full = full_projects(prev, out)
    for change in full_changes(prev, out, full.keys(), costs):
        note = '' if full[change.project] else ' (different CPU or VM size; requires paired confirmation)'
        # A full project's peak memory goes against the median of its last runs (performance.memory_baseline): a
        # single run's peak varies with which modules overlap at it.
        if change.metric == PROJECT_MEMORY and (median := memory_baseline(out, change.project)) is not None:
            change = replace(change, before=median)
            note = f' against the median of its last {MEMORY_HISTORY} runs' + note
        if regression(change):
            performance[change.item] = change.report() + note
    # Fixture tests recorded as known failures (bench/fixtures-known.txt: a test, its owner, why) are not newly failing
    # while they fail: the board names them with their owners, and a known one that passes again, so its line goes.
    known = {}
    for line in (Path(repo) / 'bench' / 'fixtures-known.txt').read_text().splitlines():
        if line.strip() and not line.startswith('#'):
            test, owner, *why = line.split(maxsplit=2)
            known[f'fixture {test}'] = f'{owner}{": " + why[0] if why else ""}'
    results = {f'fixture {json.loads(l)["test"]}': json.loads(l)['pass']
               for l in (out / 'fixtures' / 'results.jsonl').read_text().splitlines()} \
        if 'fixtures' not in missing and (out / 'fixtures' / 'results.jsonl').exists() else {}
    failing = ((before - items) | performance.keys()) - known.keys()
    (out / 'newly-failing.txt').write_text(''.join(
        f'{p}\n    {performance[p]}\n' if p in performance else f'{p}\n{report(p)}' for p in sorted(failing)
    ))
    print(f'against {prev.name} ({(prev / "revision").read_text().strip()[:12]}):')
    for item, who in sorted(known.items()):
        if item in results:
            print(f'  known failing, {who}: {item}' if not results[item] else
                  f'  known failure passes now (remove it from bench/fixtures-known.txt): {item}')
    # A newly failing item can be the shared data's when the two runs read different generations of it
    # (OUT/generation-changed.txt; the bisection checks it at both revisions).
    def generation(p):
        m = re.search(r'^shared data generation (\S+)', (p / 'timing.txt').read_text(), re.M) if (p / 'timing.txt').exists() else None
        return m.group(1) if m else None
    if generation(prev) != generation(out):
        note = f'shared data generation {generation(prev)} at {prev.name}, {generation(out)} here: newly failing items can be the data\'s'
        (out / 'generation-changed.txt').write_text(note + '\n')
        print(f'  {note}')
    # Instruction counts depend on the build's target, on whether Lean code ran from native code, and on each part's
    # processor (cpus.txt).
    a, b = cpu_settings(prev), cpu_settings(out)
    if a.get('target') != b.get('target'):
        print(f'  new reference: built for {b.get("target", "an unknown target")}, the previous run for '
              f'{a.get("target", "an unknown target")}; instruction counts are NOT comparable with it')
        (out / 'timing.txt').open('a').write(f'new reference: built for {b.get("target")}\n')
    if a.get('native') != b.get('native'):
        print(f'  new reference: native code {b.get("native", "off")}, the previous run\'s {a.get("native", "off")}; '
              f'instruction counts are NOT comparable with it')
        (out / 'timing.txt').open('a').write(f'new reference: native code {b.get("native", "off")}\n')
    differ = sorted(k for k in a.keys() & b.keys() if k not in ('target', 'native') and a[k] != b[k])
    if differ:
        print('  instruction counts are NOT comparable with it: ' + ', '.join(f'{k} ran on {b[k]} here, {a[k]} there' for k in differ))
    for p in sorted(failing):
        print(f'  newly failing: {p}')
        if p in performance:
            print(f'    {performance[p]}')
    for p in sorted(items - before):
        print(f'  newly passing: {p}')
for h in heads:
    print(h)
EOF
find "$out/term" "$out/verification" -type f ! -name gate.jsonl ! -name elab.jsonl ! -name corpus.jsonl -delete 2>/dev/null || true
find "$out/term" "$out/verification" -depth -type d -empty -delete 2>/dev/null || true
[ ! -d "$out/files" ] || find "$out/files" -mindepth 2 -maxdepth 2 ! -name status.jsonl ! -name memory.json ! -name memory-samples.jsonl ! -name trace.jsonl ! -name wall.json -exec rm -rf {} +
find "$out/rc-check" "$out/rc-check-interp" "$out/heap-check" -mindepth 2 -maxdepth 2 ! -name status.jsonl ! -name memory.json ! -name memory-samples.jsonl -exec rm -rf {} + 2>/dev/null || true
rm -rf "$out"/interp/*/verification "$out"/interp/*/files
rm -rf "$b"
# passes.txt last: it marks the run as having its board (the watcher's and the next runs' previous), so only once the
# regression files and the cleanup are done.
mv "$out/passes.txt.tmp" "$out/passes.txt"
