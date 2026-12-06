#!/usr/bin/env python3
"""collect.py: publish the progress dashboard from the validation, dependency, Mathlib check, Lean test suite,
nightly (the memory milestone and the heartbeat report) and Kernel Arena lanes under ~/code/leap-scratch, along with
agent productivity.
Append finished records to ~/sites/leap/data/history.ndjson and publish the page and its data in ~/sites/leap/current.
The current spend reports are read on each collection."""
import fcntl, json, re, statistics, subprocess, sys, time, urllib.error, urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import span
closure_board = __import__('closure-board')
sys.path.insert(0, str(HERE))
import velocity

HOME = Path.home()
SCRATCH = HOME / 'code/leap-scratch'
REPO = HOME / 'code/leap'
SITE = HOME / 'sites/leap'
HISTORY = SITE / 'data/history.ndjson'
WEBROOT = SITE / 'current'
PROJECTS = ('aeneas', 'comppoly', 'compstark')
STAGES = ('load', 'parse', 'elaborate', 'compile', 'check', 'write')
RUN = re.compile(r'^\d{4}-\d{4}-[0-9a-f]{7,}$')
# A dependency run whose board has not changed for longer than its service may run is over.
DAILY_DONE = 26 * 3600


def iso(path):
    return datetime.fromtimestamp(path.stat().st_mtime, timezone.utc).isoformat(timespec='seconds')


def text(path):
    return path.read_text() if path.is_file() else ''


def commit_time(sha):
    r = subprocess.run(['git', '-C', str(REPO), 'show', '-s', '--format=%cI', sha], capture_output=True, text=True)
    return r.stdout.strip() or None


def number(cell):
    m = re.match(r'^-?[0-9][0-9,]*(\.[0-9]+)?', cell.strip())
    return float(m.group(0).replace(',', '')) if m else None


def fraction(cell):
    m = re.search(r'([0-9]+)\s*/\s*([0-9]+)', cell)
    return [int(m.group(1)), int(m.group(2))] if m else None


def table(md):
    """A markdown board with one column per project: {section: {label: {project: cell}}}."""
    rows, header, section = {}, None, ''
    for line in md.splitlines():
        if not line.startswith('|'):
            continue
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        if header is None:
            header = cells[1:]
            continue
        if cells[0].startswith('---'):
            continue
        if cells[0].startswith('**'):
            section = cells[0].strip('*')
            continue
        rows.setdefault(section, {})[cells[0]] = dict(zip(header, cells[1:]))
    return rows


def files_board(out):
    rows = table(text(out / 'file-board.md'))
    modules, memory, speed = rows.get('modules', {}), rows.get('memory (GiB)', {}), rows.get('speed', {})
    compatible = next((v for k, v in modules.items() if k.startswith('of those')), {})
    result = {}
    for p in modules.get('all', {}):
        r = {
            'all': number(modules['all'][p]),
            'built': number(modules.get('built on own imports', {}).get(p, '')),
            'compatible': number(compatible.get(p, '')),
            'failed': number(modules.get('failed', {}).get(p, '')),
            'standIns': number(modules.get('measured on stand-ins (not ours)', {}).get(p, '')),
            'geomean': number(speed.get('geomean of stock over ours', {}).get(p, '')),
            'span': number(speed.get('8-core span (G)', {}).get(p, '')),
            'stockSpan': number(speed.get('stock 8-core span (G)', {}).get(p, '')),
            # RAM: the build cgroup's peak anonymous memory, the headline, and its process tree's peak PSS, the second
            # check, leap's and stock's; the peak with the page cache read (and that cache) is a diagnostic.
            'peakAnon': number(memory.get('leap peak anonymous memory', {}).get(p, '')),
            'stockPeakAnon': number(memory.get('stock lake build peak anonymous memory', {}).get(p, '')),
            'peakPss': number(memory.get('leap peak PSS', {}).get(p, '')),
            'stockPeakPss': number(memory.get('stock lake build peak PSS', {}).get(p, '')),
            'peakMemory': number(memory.get('leap peak memory with page cache (diagnostic)', {}).get(p, '')),
            'stockPeakMemory': number(memory.get('stock lake build peak memory with page cache (diagnostic)', {}).get(p, '')),
            'pageCache': number(memory.get('leap page cache at that peak (diagnostic)', {}).get(p, '')),
            'stockPageCache': number(memory.get('stock lake build page cache at that peak (diagnostic)', {}).get(p, '')),
        }
        result[p] = {k: v for k, v in r.items() if v is not None}
    cycles(out, result)
    return result


def cycles(out, files):
    """Each project's 8-core span in cycles (user plus kernel), leap's build in lanes from its trace.jsonl and stock's
    from its baseline rows, into FILES[P]['spanCycles'] and ['stockSpanCycles'] (G), each where every unit has cycles
    and, for leap, the build's counters were not time-shared (memory.json's countersTimeShared)."""
    for p in PROJECTS:
        d = out / 'files' / p
        records = [json.loads(line) for line in text(d / 'trace.jsonl').splitlines() if line.strip()]
        if records and all(span.CYCLES(r) is not None for r in records) \
                and not json.loads(text(d / 'memory.json') or '{}').get('countersTimeShared'):
            files.setdefault(p, {})['spanCycles'] = span.span(span.in_lanes(span.trace(records, span.CYCLES))) / 1e9
        baseline = SCRATCH / 'baseline-run/out' / p / 'baseline.jsonl'
        rows = [json.loads(line) for line in text(baseline).splitlines()]
        if rows and all(span.CYCLES(r) is not None for r in rows):
            files.setdefault(p, {})['stockSpanCycles'] = span.span(span.stock_trace(
                baseline, SCRATCH / f'verif-elab/{p}-env/modules', span.CYCLES)) / 1e9


def kernel_check(out):
    """Per project, our kernel check (the check stage) against stock's kernel replaying the same module
    (file-build/stock-kernel.sh in baseline-run/kernel), summed over the modules built on own imports and compatible
    whose replay stock's kernel accepted."""
    result = {}
    for p in PROJECTS:
        stock = {r['module']: r['instructions'] for line in text(SCRATCH / 'baseline-run/kernel' / f'{p}.jsonl').splitlines()
                 for r in (json.loads(line),) if r['ok']}
        ours = [(r['instructions']['check'], stock[r['module']]) for line in text(out / 'files' / p / 'status.jsonl').splitlines()
                for r in (json.loads(line),) if r['status'] == 'built' and r.get('compatible') and not r['onStandIns']
                and r['module'] in stock]
        if ours:
            result[p] = {'ours': sum(o for o, _ in ours), 'stock': sum(s for _, s in ours), 'modules': len(ours)}
    return result


def term_board(out):
    t = text(out / 'term-board.txt')
    m = re.search(r'^pass ([0-9]+)/([0-9]+)', t, re.M)
    i = re.search(r'^instructions ([0-9.]+) G .*stock Lean ([0-9.]+) G', t, re.M)
    r = {}
    if m:
        r['pass'] = [int(m.group(1)), int(m.group(2))]
    if i:
        r['instructions'], r['stock'] = float(i.group(1)), float(i.group(2))
    return r


def verif_board(out):
    r = {}
    for line in text(out / 'verif-board.txt').splitlines():
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        if line.startswith('| ') and len(cells) >= 10 and fraction(cells[1]):
            r[cells[0]] = {'pass': fraction(cells[1]), 'geomean': number(cells[9])}
    return r


def guards(out, sha):
    """The guard modules' instructions (perf parts, ours over compatible modules on own imports) against stock's
    baseline, and each guard closure's peak memory and 8-core span."""
    listing = subprocess.run(['git', '-C', str(REPO), 'show', f'{sha}:bench/file-build/guards.txt'],
                             capture_output=True, text=True).stdout
    targets = {}
    for line in listing.splitlines():
        if line and not line.startswith('#'):
            p, m = line.split()[:2]
            targets.setdefault(p, set()).add(m)
    complete = set(text(out / 'complete.txt').split())
    result = {}
    for p in PROJECTS:
        d = out / 'performance/files' / p
        if f'perf-{p}' not in complete or not (d / 'status.jsonl').is_file():
            continue
        stock = {}
        baseline = SCRATCH / 'baseline-run/out' / p / 'baseline.jsonl'
        for line in text(baseline).splitlines():
            row = json.loads(line)
            if row['ok']:
                stock[row['module']] = row['instructions']
        modules = {}
        for line in (d / 'status.jsonl').read_text().splitlines():
            row = json.loads(line)
            m = row['module']
            if m in targets.get(p, ()) and row['status'] == 'built' and row.get('compatible') and not row['onStandIns'] \
                    and m in stock:
                modules[m] = [sum(row['instructions'][k] for k in STAGES), stock[m]]
        r = {'modules': modules}
        memory = json.loads(text(d / 'memory.json') or '{}')
        for key, name in (('peakCgroup', 'peakAnon'), ('peakPss', 'peakPss'), ('peakMemory', 'peakMemory')):
            if type(memory.get(key)) is int:
                r[name] = memory[key]
        if (d / 'trace.jsonl').is_file():
            r['span'] = span.span(span.read(d / 'trace.jsonl'))
        stock_memory = json.loads(text(SCRATCH / 'baseline-run/guard-memory' / f'{p}.json') or '{}')
        if sorted(stock_memory.get('targets', [])) == sorted(targets.get(p, ())):
            for key, name in (('peakCgroup', 'stockPeakAnon'), ('peakPss', 'stockPeakPss'), ('peakMemory', 'stockPeakMemory')):
                if key in stock_memory:
                    r[name] = stock_memory[key]
        result[p] = r
    return result


def wall(out, files):
    """Each project's full build's wall time on 8 CPUs (files-P's wall.json, with its lanes and machine) into
    FILES[P]['wall'], with stock's wall time on the same CPU model and VM type (stock-wall/MACHINE/P.json)."""
    for p in PROJECTS:
        w = text(out / 'files' / p / 'wall.json')
        if not w:
            continue
        w = json.loads(w)
        r = {'ours': w['wall'], 'lanes': w['lanes'], 'machine': w.get('machine')}
        stock = text(SCRATCH / 'stock-wall' / str(w.get('machine')) / f'{p}.json')
        if stock:
            r['stock'] = json.loads(stock)['wall']
        files.setdefault(p, {})['wall'] = r


def selfhost(out):
    """The selfhost part's numbers (reported, not gated): the Lean-test sample's passes and Lean core's guard modules
    compatible on own imports over the toolchain leap builds, or why that toolchain did not build; None without the part."""
    d = out / 'selfhost'
    if not d.is_dir():
        return None
    if (d / 'report').exists():
        return {'report': text(d / 'report').strip()}
    tests = [json.loads(l) for l in text(d / 'tests/ours-0.jsonl').splitlines() if l.strip()]
    core = json.loads(text(d / 'core/summary.json') or '{}')
    return {'tests': {'pass': sum(bool(r.get('pass')) for r in tests), 'total': len(tests)},
            'core': {'compatible': core.get('compatibleOnOwnImports', 0), 'expected': core.get('expected', 0)}}


def validation(out):
    sha = text(out / 'revision').strip()
    complete = set(text(out / 'complete.txt').split())
    parts = set(text(out / 'parts.txt').split())
    files = files_board(out)
    wall(out, files)
    return {
        'source': 'validate', 'run': out.name, 'time': iso(out / 'passes.txt'), 'revision': sha,
        'commitTime': commit_time(sha), 'incomplete': sorted(parts - complete) if parts and complete else [],
        'files': files, 'kernel': kernel_check(out), 'term': term_board(out), 'verification': verif_board(out), 'guards': guards(out, sha),
        'selfhost': selfhost(out),
    }


def deps(out):
    sha = text(out / 'revision').strip()
    parts, part = {}, None
    for line in text(out / 'board.txt').splitlines():
        m = re.match(r'^([a-z-]+): ([0-9]+)/([0-9]+) compatible on own imports, (complete|INCOMPLETE)', line)
        if m:
            part = m.group(1) if m.group(4) == 'complete' else None
            if part:
                parts[part] = {'compatible': int(m.group(2)), 'expected': int(m.group(3)), 'packages': {}}
            continue
        m = re.match(r'^  ([A-Za-z0-9_-]+): ([0-9]+)/([0-9]+) compatible, ([0-9]+) built on own imports', line)
        if m and part:
            parts[part]['packages'][m.group(1)] = [int(m.group(2)), int(m.group(3))]
        elif not line.startswith('  '):
            part = None
    return {'source': 'deps', 'run': out.name, 'time': iso(out / 'board.txt'), 'revision': sha,
            'commitTime': commit_time(sha), 'parts': parts}


def lean_core_records(parts, seen):
    """Declaration and IR compatibility on own imports, per package in each completed core or lean part.

    The lane's owner map includes root modules and assigns LeanExport to Lean. The denominator is every module
    the part planned. IR comparison can return true with proven renames in irDifference, or no verdict at all.
    """
    for when, run, part, revision in parts:
        key = f'{run}/{part}'
        if part not in ('core', 'lean') or ('lean-core', key) in seen:
            continue
        directory = closure_board.part_dir(run, part)
        owners = json.loads(text(directory / 'owners.json') or '{}')
        rows = closure_board.statuses(directory / 'status.jsonl')
        if not owners or owners.keys() != rows.keys():
            continue
        packages = {}
        for module, owner in owners.items():
            row = rows[module]
            counts = packages.setdefault(owner, {'total': 0, 'declarations': 0, 'ir': 0, 'irMeasured': 0})
            own_imports = row['status'] == 'built' and row.get('onStandIns') is False
            ir = row.get('irCompatible')
            counts['total'] += 1
            counts['declarations'] += own_imports and row.get('compatible') is True
            counts['ir'] += own_imports and ir is True
            counts['irMeasured'] += type(ir) is bool
        yield {'source': 'lean-core', 'run': key, 'time': when, 'revision': revision, 'packages': packages}


def mathlib_check(out):
    rows = closure_board.statuses(out / 'status.jsonl')
    ours = sum(r['status'] == 'built' and r.get('compatible') is True for r in rows.values())
    return {'source': 'mathlib-check', 'run': out.name, 'time': iso(out / 'finished'),
            'revision': text(out / 'revision').strip(), 'ours': ours, 'total': len(rows),
            'culprits': text(out / 'culprits.txt').strip(), 'failed': (out / 'failed').exists()}


def daily_spend():
    for path in sorted((SCRATCH / 'spend').glob('????-??-??.json')):
        try:
            r = json.loads(path.read_text())
        except json.JSONDecodeError:  # The current day's report can be rewritten during collection.
            continue
        yield {'day': r['day'], 'hours': r['hours'], 'total': r['total'],
               'groups': {k: v['dollars'] for k, v in r['groups'].items()}}


def lean_tests(out):
    sha = text(out / 'revision').strip()
    rows = table(text(out / 'board.md')).get('', {})
    dirs = {}
    for d, cells in rows.items():
        ours, stock = fraction(cells.get('ours pass', '')), number(cells.get('stock passes', ''))
        if ours and ours[1]:
            dirs[d] = {'pass': ours, 'run': number(cells.get('run', '')), 'stock': stock}
    return {'source': 'tests', 'run': out.name, 'time': iso(out / 'board.md'), 'revision': sha,
            'commitTime': commit_time(sha), 'dirs': dirs}


def lean_tests_lane():
    """The Lean test suite lane's latest run (bench/lean-tests/daily.sh), finished or not, so that the page says when its
    numbers are not the latest run's."""
    runs = [d for d in sorted((SCRATCH / 'lean-tests/runs').iterdir()) if RUN.match(d.name) and (d / 'revision').is_file()]
    if not runs:
        return None
    d = runs[-1]
    return {'run': d.name, 'time': iso(d / 'revision'), 'finished': (d / 'finished').is_file()}


def arena(out):
    """leap-kernel's daily Kernel Arena run (kernel-arena/daily.sh): its exit status, user instructions, wall time and
    peak resident set on the arena's Mathlib export, the export's sha256, the processor and, when it did not accept,
    the start of its output."""
    r = json.loads(text(out / 'result.json'))
    sha = text(out / 'revision').strip()
    return {'source': 'arena', 'run': out.name, 'time': iso(out / 'result.json'), 'revision': sha,
            'commitTime': commit_time(sha), 'input': text(out / 'input.sha256').split()[0], **r}


LEADERBOARD = 'https://arena.lean-lang.org/results.json'
LEADERBOARD_CHECKERS = ('official', 'con-ron', 'nano-lean')


def leaderboard(records):
    """The Kernel Arena leaderboard's published Mathlib figures of LEADERBOARD_CHECKERS (instructions, wall time, peak
    resident set, and when each was measured), as a record when they differ from the last one in RECORDS. Fetched
    only when the published results changed since the last fetch (their ETag, kept beside the history); a fetch that
    fails leaves the figures to the next collection."""
    etag = HISTORY.parent / 'leaderboard.etag'
    request = urllib.request.Request(LEADERBOARD, headers={'If-None-Match': text(etag).strip()} if text(etag) else {})
    try:
        with urllib.request.urlopen(request, timeout=60) as response:
            published = json.load(response)
            tag = response.headers.get('ETag')
    except (urllib.error.URLError, TimeoutError):  # unchanged (304), or unreachable this time
        return None
    results = {r['checker']: r for r in published['results'] if r['test'] == 'mathlib' and r['checker'] in LEADERBOARD_CHECKERS}
    test = next(t for t in (published['tests'].values() if isinstance(published['tests'], dict) else published['tests'])
                if t['name'] == 'mathlib')
    checkers = {c: {'status': r['status'], 'instructions': r['instructions'], 'wall': r['wall_time'],
                    'maxRssKiB': r['max_rss'] // 1024, 'date': r['date']} for c, r in results.items()}
    last = next((r for r in reversed(records) if r['source'] == 'leaderboard'), None)
    if tag:
        atomic_write(etag, tag + '\n')
    if last and last['checkers'] == checkers and last['input'] == test['sha256']:
        return None
    return {'source': 'leaderboard', 'run': published['meta']['git_revision'], 'revision': published['meta']['git_revision'],
            'time': datetime.now(timezone.utc).isoformat(timespec='seconds'), 'input': test['sha256'], 'checkers': checkers}


AGENT_TIME = HOME / 'code/agents/tools/agent-time/agent_time.py'
TEAMS = {'mcp:c642a784-edbe-43e6-80d7-5aeeb869d4c9': 'leap', 'mcp:0e086405-7fd0-47ae-b6f9-0ea87f294c3d': 'kernel'}
AGENTS_SINCE = datetime(2026, 11, 18, tzinfo=timezone.utc)
AGENT_HOURS_PER_COLLECTION = 3


def agent_hours(seen):
    """Hourly records of the teams' agents (their sessions in TEAMS' T3 projects): each session's seconds per category
    in the hour, from agent_time.py. The complete hours since AGENTS_SINCE not in SEEN, newest first, at most
    AGENT_HOURS_PER_COLLECTION per collection (each takes agent_time.py some 20 seconds)."""
    end = datetime.now(timezone.utc).replace(minute=0, second=0, microsecond=0)
    done = 0
    while end > AGENTS_SINCE and done < AGENT_HOURS_PER_COLLECTION:
        hour = end - timedelta(hours=1)
        if ('agents', hour.isoformat()) not in seen:
            rows = json.loads(subprocess.run([sys.executable, '-B', str(AGENT_TIME), 'all', '--json', '--since', hour.isoformat(),
                                              '--until', end.isoformat()], capture_output=True, text=True, check=True).stdout)
            yield {'source': 'agents', 'run': hour.isoformat(), 'time': end.isoformat(),
                   'sessions': [{'id': r['id'], 'session': r['session'], 'team': TEAMS[r['project']], 'seconds': r['seconds']}
                                for r in rows if r['project'] in TEAMS]}
            done += 1
        end = hour


MILESTONE = SCRATCH / 'memory-milestone'


def stock_milestone(result):
    """Stock's measurement for a leap result's Mathlib pin, toolchain and shape (root: Mathlib as the workspace; user: a
    fresh project's dependency) (memory-milestone/stock/PIN-LEAN[-user]/*/result.json, bench/memory-milestone/run.sh
    stock's, made when the pin or toolchain changes): the median of its runs, each measure over the runs that have it."""
    shape = result.get('shape', 'root')
    runs = [json.loads(text(f)) for f in sorted(MILESTONE.glob(f"stock/{result['mathlib'][:12]}-*/*/result.json"))]
    runs = [r for r in runs if r['exit'] == 0 and r.get('shape', 'root') == shape]
    if not runs:
        return None
    median = lambda k: statistics.median(v) if (v := [r[k] for r in runs if k in r]) else None
    return {'peakCgroup': median('peakCgroup'), 'peakPss': median('peakPss'), 'wallSeconds': median('wallSeconds'), 'runs': len(runs)}


def milestone(d, run):
    """A memory milestone run RUN (bench/memory-milestone/run.sh leap's result.json in D), with stock's for its Mathlib pin.
    Its method: the milestone's own (run.sh; the default), or an earlier cold all-Mathlib run of main from a worker's
    harness (harness), or of main with a diagnostic probe or perf sampling (probe), with a note on what set it apart."""
    r = json.loads(text(d / 'result.json'))
    leap = {k: r[k] for k in ('exit', 'wallSeconds', 'peakCgroup', 'peakPss', 'peakCgroupPrivate', 'peakCgroupShmem',
                              'peakCgroupMapped') if k in r}
    main = r.get('main', r['revision'])
    return {'source': 'milestone', 'run': run, 'time': r.get('time') or iso(d / 'result.json'), 'revision': r['revision'],
            'main': main, 'commitTime': commit_time(main), 'mathlib': r['mathlib'], 'method': r.get('method', 'milestone'),
            'shape': r.get('shape', 'root'),
            'note': r.get('note', ''), 'leap': leap, 'stock': stock_milestone(r)}


def deps_milestone(d):
    """The dependency lane's all-of-Mathlib part (validate-deps/RUN's mathlib-all, D the run): its build cgroup's anon
    peak and its process tree's Pss (deps-part.sh's memory.json) and its wall (timing.txt), against stock's runs of
    Mathlib as the workspace at the pin it built (the lane builds Mathlib's own modules, not a project over them). Its
    method and shape are `deps`: a different pipeline (dependencies.py over a dependency set), shown apart."""
    m = json.loads(text(d / 'mathlib-all/memory.json'))
    revision = text(d / 'revision').strip()
    wall = next(int(l.split()[-2]) for l in text(d / 'timing.txt').splitlines() if l.startswith('mathlib-all:'))
    return {'source': 'milestone', 'run': f'{d.name}/mathlib-all', 'time': iso(d / 'mathlib-all.ended'), 'revision': revision,
            'main': revision, 'commitTime': commit_time(revision), 'mathlib': m['mathlib'], 'method': 'deps', 'shape': 'deps',
            'note': '', 'leap': {'exit': 0, 'wallSeconds': wall, 'peakCgroup': m['peakCgroup'], 'peakPss': m['peakTreePss']},
            'stock': stock_milestone({'mathlib': m['mathlib'], 'shape': 'root'})}


def milestone_runs():
    """Every cold all-Mathlib measurement of main, read afresh at each publish so that stock's median covers all of its
    runs: the milestone's runs (memory-milestone/runs), a nightly's memory-milestone shards (root, user) and the
    dependency lane's mathlib-all parts that passed and recorded their memory."""
    for d in sorted(MILESTONE.glob('runs/*')):
        if (d / 'result.json').is_file():
            yield milestone(d, d.name)
    for d in sorted((SCRATCH / 'nightly').glob('main-*')):
        for shard in ('memory-milestone', 'memory-milestone-user'):
            if (d / shard / 'result.json').is_file():
                yield milestone(d / shard, f'{d.name}/{shard}')
    for d in sorted((SCRATCH / 'validate-deps').iterdir()):
        if 'mathlib-all: exit 0,' in text(d / 'timing.txt') and 'mathlib' in json.loads(text(d / 'mathlib-all/memory.json') or '{}'):
            yield deps_milestone(d)


def heartbeats(d):
    """A nightly's heartbeat report (bench/heartbeats/report.py's summary.json in D)."""
    out = d.parent
    return {'source': 'heartbeats', 'run': out.name, 'time': iso(d / 'summary.json'),
            'revision': text(out / 'revision').strip() if (out / 'revision').is_file() else '',
            **json.loads(text(d / 'summary.json'))}


def finished_runs():
    """(source, directory, reader) of every finished run on disk."""
    now = time.time()
    for d in sorted((SCRATCH / 'validate').iterdir()):
        if RUN.match(d.name) and (d / 'passes.txt').is_file() and (d / 'revision').is_file():
            yield 'validate', d, validation
    pending = {text(f).strip() for f in (SCRATCH / 'remote/deps-pending').glob('*')}
    for d in sorted((SCRATCH / 'validate-deps').iterdir()):
        board = d / 'board.txt'
        if RUN.match(d.name) and board.is_file() and \
                ((d / 'finished').exists() or (str(d) not in pending and now - board.stat().st_mtime > DAILY_DONE)):
            yield 'deps', d, deps
    # Every finished check, a failed one or one that did not build (no statuses) included, which the page marks.
    for d in sorted((SCRATCH / 'mathlib-check').glob('*')):
        if RUN.match(d.name) and (d / 'finished').is_file():
            yield 'mathlib-check', d, mathlib_check
    # A nightly's heartbeat report.
    for d in sorted((SCRATCH / 'nightly').glob('main-*')):
        if (d / 'heartbeats/summary.json').is_file():
            yield 'heartbeats', d, lambda d: heartbeats(d / 'heartbeats')
    for d in sorted((SCRATCH / 'kernel-arena/runs').glob('*')):
        if RUN.match(d.name) and (d / 'finished').exists():
            yield 'arena', d, arena
    for d in sorted((SCRATCH / 'lean-tests/runs').iterdir()):
        board = d / 'board.md'
        if not RUN.match(d.name) or not board.is_file():
            continue
        # Checkpointed runs write progress boards and mark completion explicitly. Legacy boards require both shard outputs.
        shards = (d / f'ours-{k}.jsonl' for k in range(2))
        if (d / 'finished').is_file() or (not (d / 'generation').is_file() and
                                         all(f.is_file() and f.stat().st_size for f in shards)):
            yield 'tests', d, lean_tests


def atomic_write(path, content):
    tmp = path.with_name(f'.{path.name}.tmp')
    tmp.write_text(content)
    tmp.replace(path)


def main():
    HISTORY.parent.mkdir(parents=True, exist_ok=True)
    WEBROOT.mkdir(parents=True, exist_ok=True)
    with open(HISTORY.parent / '.lock', 'w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        records = [json.loads(l) for l in text(HISTORY).splitlines() if l.strip()]
        seen = {(r['source'], r['run']) for r in records}
        completed_parts = closure_board.completed_parts()
        with open(HISTORY, 'a') as history:
            for source, d, read in finished_runs():
                if (source, d.name) in seen:
                    continue
                record = read(d)
                history.write(json.dumps(record, sort_keys=True) + '\n')
                records.append(record)
                print(f'collected {source} {d.name}')
            for record in lean_core_records(completed_parts, seen):
                history.write(json.dumps(record, sort_keys=True) + '\n')
                records.append(record)
            for record in agent_hours(seen):
                history.write(json.dumps(record, sort_keys=True) + '\n')
                history.flush()
                records.append(record)
            if (record := leaderboard(records)):
                history.write(json.dumps(record, sort_keys=True) + '\n')
                records.append(record)
        records.sort(key=lambda r: (r['time'], r['source'], r['run']))
        # Aeneas end to end (closure-board.py) at the newest validation and dependency parts on disk, again as each
        # validation or completed part arrives.
        seen = {(r['source'], r['run']) for r in records}
        events = sorted([(v[0], 'validate', v) for v in closure_board.validations('aeneas')] +
                        [(p[0], 'part', p) for p in completed_parts])
        cache, validation, parts, latest = {}, None, [], None
        with open(HISTORY, 'a') as history:
            for when, kind, e in events:
                if kind == 'validate':
                    validation, last = e, f'validate/{e[1]}'
                else:
                    parts = [p for p in parts if p[1:3] != e[1:3]] + [e]
                    last = f'{e[1]}/{e[2]}'
                if validation is None or not parts:
                    continue
                latest = (validation, list(parts))
                run = f'{validation[1]}+{last}'
                if ('e2e', run) in seen:
                    continue
                c = closure_board.closure('aeneas', validation, parts, cache)
                record = {'source': 'e2e', 'run': run, 'time': when, 'validation': c['validation'],
                          'revision': c['revision'], 'packages': c['packages'], 'sources': c['sources']}
                history.write(json.dumps(record, sort_keys=True) + '\n')
                records.append(record)
                seen.add(('e2e', run))
                print(f'collected e2e {run}')
        if latest:
            c = closure_board.closure('aeneas', *latest, cache)
            atomic_write(WEBROOT / 'aeneas-e2e.json', json.dumps(
                {k: c[k] for k in ('validation', 'revision', 'sources', 'roots')}, indent=1) + '\n')
        records.sort(key=lambda r: (r['time'], r['source'], r['run']))
        data = {s: [r for r in records if r['source'] == s] for s in
                ('validate', 'deps', 'lean-core', 'mathlib-check', 'tests', 'wall', 'e2e', 'arena', 'leaderboard', 'agents',
                 'heartbeats')}
        data['milestone'] = sorted(milestone_runs(), key=lambda r: r['time'])
        # Steps in a series that a change of what is measured made, not a change of speed (steps.json).
        data['steps'] = json.loads((HERE / 'steps.json').read_text())
        data['spend'] = list(daily_spend())
        data['leanTestsLane'] = lean_tests_lane()
        data['velocity'] = velocity.velocity()
        atomic_write(WEBROOT / 'data.json', json.dumps(data, sort_keys=True, separators=(',', ':')))
        atomic_write(WEBROOT / 'index.html', (HERE / 'index.html').read_text())


if __name__ == '__main__':
    main()
