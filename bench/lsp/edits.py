#!/usr/bin/env python3
"""edits.py prepare OUT ARM | unit OUT ARM | inputs: how long after a one-line edit in the editor the whole file is right, by stock Lean's
language server or leap's, on the CPUs that BENCH_CPUS names.

FILES are the files edited, each with its project in the shared data. ARM is `stock` or a leap checkout with its measured build
(bench/measure-build.sh). prepare gives ARM a copy of its own of each project (~/stock-builds/edits/stock or .../leap) and builds there, with
ARM, what the files import, and the files; its logs go to OUT. unit measures, and writes OUT/records.json: one record, whose window's
wallSeconds adds up the files' medians, with each file's seconds beside it. inputs prints, as JSON,
what decides stock's times beside what decides its builds' (bench/qualified/build.py inputs): this script and the projects.

A file is opened, and when it is done, one line is put in and taken out again, in up to two theorems: the file's first with at least two tactics and the one nearest its
middle; in each a `skip` before the middle tactic, then a line with an error there. An edit's `whole` is the time until the server answers `textDocument/waitForDiagnostics`:
what somebody waits for it, with the server's own delay before it reports (stock's is 200 ms by default), and not the time of elaboration. Its `error` is the time until the
error that was put in is there. The files have no errors of their own: any at all when one is opened, after a
`skip` or when the line is out again, and any outside the broken proof, makes the measurement no measurement."""
import contextlib
import ctypes
import hashlib
import json
import os
from pathlib import Path
import queue
import re
import signal
import statistics
import subprocess
import sys
import threading
import time

REPO = Path(__file__).resolve().parent.parent.parent
sys.path[:0] = [str(REPO / 'bench'), str(REPO / 'bench/qualified')]
from build import sources  # noqa: E402
from window import parse_cpus  # noqa: E402

SHARED = Path.home() / 'code/leap-scratch/projects'
COPIES = Path.home() / 'stock-builds/edits'
FILES = {
    'Clean': ['Clean/Circomlib/Gates.lean', 'Clean/Gadgets/SHA256/Maj32.lean', 'Clean/Halo2/Keygen/Semantics.lean', 'Clean/Tables/BLAKE3/ProcessBlocksInductive.lean'],
    'CompPoly': ['CompPoly/Bivariate/CMvEquiv.lean', 'CompPoly/Fields/Binary/AdditiveNTT/Intermediate.lean', 'CompPoly/Multivariate/Lawful.lean', 'CompPoly/Univariate/Raw/Ops.lean'],
    'Strata': ['Strata/DL/Lambda/LExprDenoteBeta.lean', 'Strata/DL/Lambda/LExprTypeSpecProps.lean', 'Strata/Languages/Core/IncrementalSolveCorrect.lean',
               'Strata/Languages/Core/Typing/Soundness/TypingAssumptions.lean'],
}
THEOREM = re.compile(r'(@\[.*\] *)?((private|protected|omit .* in) )*(theorem|lemma)\b')
WRONG = 'nope_undefined'
SILENCE = 900  # seconds without a word of the server
ENDING = 30  # seconds that the end of its processes may take
PR_SET_CHILD_SUBREAPER = 36


class Failed(Exception):
    """Why there is no measurement."""


def theorems(lines):
    """Each theorem of LINES whose proof has at least two tactics side by side: its first line, the line after its last, those tactics' lines and their indentation."""
    i = 0
    while i < len(lines):
        if not THEOREM.match(lines[i]):
            i += 1
            continue
        j = i + 1
        while j < len(lines) and (not lines[j].strip() or lines[j][0].isspace() or lines[j][0] == '|'):
            j += 1
        by = next((k for k in range(i, j) if re.search(r'(:=|=>) by$', lines[k].rstrip())), None)
        first = None if by is None else next((k for k in range(by + 1, j) if lines[k].strip() and not lines[k].strip().startswith('--')), None)
        if first is not None:
            pad = len(lines[first]) - len(lines[first].lstrip())
            tactics = [k for k in range(by + 1, j) if re.match(r' {%d}[^\s\-·|)}\]]' % pad, lines[k])]
            if pad and len(tactics) >= 2:
                yield i, j, tactics, ' ' * pad
        i = j


def places(lines):
    """The theorems edited in LINES."""
    found = list(theorems(lines))
    if not found:
        raise Failed('no theorem to edit')
    middle = min(found, key=lambda t: abs(t[0] - len(lines) / 2))
    return [found[0]] + ([middle] if middle != found[0] else [])


def descendants(pid):
    """The processes that PID started, and those that they did, which are in sessions of their own too."""
    children = {}
    for p in Path('/proc').iterdir():
        if p.name.isdigit():
            try:
                parent = int((p / 'stat').read_text().rsplit(')', 1)[1].split()[1])
            except (FileNotFoundError, ProcessLookupError):
                continue
            children.setdefault(parent, []).append(int(p.name))
    found = [pid]
    for p in found:
        found += children.get(p, [])
    return found[1:]


def planted(errors, line):
    """Whether the error that was put in LINE is among ERRORS."""
    return any(at == line and WRONG in message for at, message in errors)


class Server:
    """The language server COMMAND in the directory PROJECT with one file open."""

    def __init__(self, command, env, project, file):
        self.uri, self.version, self.errors = (project / file).as_uri(), 0, []
        if ctypes.CDLL(None, use_errno=True).prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) != 0:
            raise OSError(ctypes.get_errno(), 'prctl')
        self.process = subprocess.Popen(command, cwd=project, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        self.inbox = queue.Queue()
        self.reader = threading.Thread(target=self.read, daemon=True)
        self.reader.start()

    def initialize(self, project):
        self.send(id=0, method='initialize', params={'processId': os.getpid(), 'rootUri': project.as_uri(),
                                                      'capabilities': {'lean': {'incrementalDiagnosticSupport': True}}})
        self.answer(0, None)
        self.send(method='initialized', params={})

    def read(self):
        out = self.process.stdout
        while True:
            length = 0
            while line := out.readline().strip():
                if line.lower().startswith(b'content-length'):
                    length = int(line.split(b':')[1])
            if not length:
                self.inbox.put((0, None))
                return
            body = out.read(length)
            self.inbox.put((time.monotonic(), json.loads(body)))

    def send(self, **message):
        body = json.dumps({'jsonrpc': '2.0', **message}).encode()
        self.process.stdin.write(b'Content-Length: %d\r\n\r\n' % len(body) + body)
        self.process.stdin.flush()

    def answer(self, request, broken):
        """The answer to REQUEST: when it came, when the error put in the line BROKEN was there (None when it was not), and the file's errors, as a client shows
        them: a version's first message replaces those of the one before, and incremental ones add to it."""
        seen, replaced = None, request == 0
        while True:
            try:
                at, m = self.inbox.get(timeout=SILENCE)
            except queue.Empty:
                raise Failed(f'the server was silent for {SILENCE} s') from None
            if m is None:
                raise Failed('the server ended')
            if 'method' in m and 'id' in m:
                self.send(id=m['id'], result=None)
                continue
            p = m.get('params') or {}
            if m.get('method') == 'textDocument/publishDiagnostics' and p['uri'] == self.uri and p['version'] == self.version:
                if not p.get('isIncremental'):
                    self.errors, replaced = [], True
                self.errors += [(d['range']['start']['line'], d['message']) for d in p['diagnostics'] if d.get('severity') == 1]
                if seen is None and planted(self.errors, broken):
                    seen = at
            if m.get('id') == request and 'method' not in m:
                if 'error' in m:
                    raise Failed(f'the server answered {m["error"]}')
                if not replaced:
                    raise Failed(f'the server sent no messages of version {self.version}')
                return at, seen, sorted(self.errors)

    def show(self, text, broken=None):
        """The file as TEXT: the seconds until it is done and until the error in the line BROKEN is there, and its errors."""
        self.version += 1
        start = time.monotonic()
        if self.version == 1:
            self.send(method='textDocument/didOpen', params={'textDocument': {'uri': self.uri, 'languageId': 'lean4', 'version': 1, 'text': text}, 'dependencyBuildMode': 'never'})
        else:
            self.send(method='textDocument/didChange', params={'textDocument': {'uri': self.uri, 'version': self.version}, 'contentChanges': [{'text': text}]})
        self.send(id=self.version, method='textDocument/waitForDiagnostics', params={'uri': self.uri, 'version': self.version})
        done, seen, errors = self.answer(self.version, broken)
        # The next edit of somebody who types comes later than the answer to this one.
        time.sleep(0.3)
        return done - start, None if seen is None else seen - start, errors

    def end(self):
        """Ends the server with all that it started: `lake serve` only waits for Lean's server, which has the pipes, and what loses its parent is adopted here."""
        with contextlib.suppress(BrokenPipeError):
            self.process.stdin.close()
        self.process.kill()
        self.process.wait()
        by = time.monotonic() + ENDING
        while left := descendants(os.getpid()):
            if time.monotonic() > by:
                raise Failed(f'processes of the server are still there: {left}')
            for pid in left:
                with contextlib.suppress(ProcessLookupError):
                    os.kill(pid, signal.SIGKILL)
                with contextlib.suppress(ChildProcessError):
                    os.waitpid(pid, os.WNOHANG)
            time.sleep(0.01)
        self.reader.join(ENDING)
        if self.reader.is_alive():
            raise Failed('something still has the pipes of the server')
        self.process.stdout.close()


def edited(command, env, project, file):
    """The seconds of FILE's opening and of each edit in it."""
    text = (project / file).read_text()
    lines = text.split('\n')
    server = Server(command, env, project, file)
    try:
        server.initialize(project)
        opened, _, errors = server.show(text)
        if errors:
            raise Failed(f'{file} opens with errors, and was built without: {errors[:3]}')
        whole, error = [], []
        for start, end, tactics, pad in places(lines):
            at = tactics[len(tactics) // 2]
            for line, broken in ((f'{pad}skip', None), (f'{pad}exact {WRONG}', at)):
                seconds, seen, errors = server.show('\n'.join(lines[:at] + [line] + lines[at:]), broken)
                # What else is wrong in a proof that is broken is its own matter.
                if errors if broken is None else not planted(errors, at) or any(not start <= e[0] <= end for e in errors):
                    raise Failed(f'{file}: after {line.strip()!r} in line {at + 1} the errors are {errors[:3]}')
                whole.append(seconds)
                if broken is not None:
                    error.append(seen)
                seconds, _, errors = server.show(text)
                if errors:
                    raise Failed(f'{file}: without {line.strip()!r} in line {at + 1} the errors are {errors[:3]}')
                whole.append(seconds)
        return {'open': opened, 'whole': whole, 'error': error}
    finally:
        server.end()


def tools(arm):
    """ARM's name here, the directory of its programs, its language server and the environment it runs in."""
    env = {'HOME': os.environ['HOME'], 'TMPDIR': os.environ.get('TMPDIR', '/tmp'), 'LANG': 'C.UTF-8', 'LAKE_NO_CACHE': '1', 'LAKE_ARTIFACT_CACHE': 'false', 'ELAN_HOME': str(Path.home() / '.elan')}
    system = f'{Path.home()}/.elan/bin:/usr/local/bin:/usr/bin:/bin'
    if arm == 'stock':
        return 'stock', ['lake', 'serve'], ['lake', 'build'], {**env, 'PATH': system}
    bin_ = COPIES / 'bin'
    bin_.mkdir(parents=True, exist_ok=True)
    (bin_ / 'leap').unlink(missing_ok=True)
    (bin_ / 'leap').symlink_to(Path(arm).resolve() / 'leap/target/measure/leap-elab')
    toolchain = subprocess.run(['bash', REPO / 'bench/leap-toolchain.sh', arm], check=True, stdout=subprocess.PIPE, text=True).stdout.strip()
    return 'leap', [str(bin_ / 'leap'), 'serve'], [str(bin_ / 'leap'), 'build'], {**env, 'PATH': f'{bin_}:{system}', 'LEAP_TOOLCHAIN': toolchain, 'LEAP_CACHE_URL': 'http://127.0.0.1:9'}


def prepare(out, arm):
    name, _, build, env = tools(arm)
    for project, files in FILES.items():
        where = COPIES / name / project
        where.mkdir(parents=True, exist_ok=True)
        # What ARM built here before stays, and is built again where it no longer fits. Of stock's builds the shared data has those of Mathlib.
        subprocess.run(['rsync', '-a', '--delete', '--copy-unsafe-links', '--chmod=u+w', '--exclude=/.lake/build', '--exclude=/.lake/leap',
                        *([] if arm == 'stock' else ['--exclude=.lake/build']), f'{SHARED / project}/', f'{where}/'], check=True)
        with open(out / f'edits-{name}-{project}.log', 'w') as log:
            if subprocess.run([*build, *(f.removesuffix('.lean').replace('/', '.') for f in files)], cwd=where, env=env, stdout=log, stderr=subprocess.STDOUT).returncode != 0:
                sys.exit(f'edits.py: {name} did not build {project} ({log.name})')


def unit(out, arm):
    os.sched_setaffinity(0, parse_cpus(os.environ.get('BENCH_CPUS', '0-7')))
    name, serve, _, env = tools(arm)
    files, why = {}, None
    try:
        for project, names in FILES.items():
            for file in names:
                files[file] = edited(serve, env, COPIES / name / project, file)
                print(file, json.dumps(files[file]), flush=True)
    except Failed as e:
        why = str(e)
    window = None if why else {'wallSeconds': sum(statistics.median(f['whole']) for f in files.values())}
    (out / 'records.json').write_text(json.dumps([{'unit': 'editor', 'cache': 'edit', 'ok': why is None, 'why': why, 'window': window, 'lanes': None, 'files': files}], indent=1) + '\n')


def main(args):
    match args:
        case ['inputs']:
            print(json.dumps({'script': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'projects': {p: sources(SHARED / p) for p in FILES}}, indent=1))
        case ['prepare' | 'unit' as step, out, arm]:
            Path(out).mkdir(parents=True, exist_ok=True)
            {'prepare': prepare, 'unit': unit}[step](Path(out).resolve(), arm if arm == 'stock' else str(Path(arm).resolve()))
        case _:
            sys.exit('usage: edits.py inputs | prepare OUT stock|TREE | unit OUT stock|TREE')


if __name__ == '__main__':
    main(sys.argv[1:])
