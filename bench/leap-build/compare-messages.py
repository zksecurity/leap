#!/usr/bin/env python3
"""Each module's messages, a `leap build`'s against stock's build of it.

`compare-messages.py stock LEAN_PATH MODULES OUT`: stock's messages of the modules the file MODULES lists (an export's
modules.txt, one module a line), each read from its Lake trace on the search path the file LEAN_PATH holds (a
lean-path.txt: `DIR/M.trace` of the first DIR that has it, whose `log` Lake replays). OUT gets one row per module that
has a trace, {module, messages: [{level, message}]}, its infos, warnings and errors in log order; a module without a
trace (Lean core's, the toolchain's) gets none.

`compare-messages.py compare STOCK LEAP OUT`: each module `leap build` built in the workspace LEAP (the statuses of
.lake/leap/dependencies and .lake/leap/build, a module both have the second's) with its messages (the build's
`M.messages`) compared with its row of STOCK, a `stock` file. Messages compare as Lake logs them: severity, line, column
and text, in order, except that consecutive messages at one position compare as a multiset: their order is the
logging code's, which can be the hash order of internal names (a linter iterating a `HashSet` of free variables), and
no equality of auxiliary numbering is asked. (Lake's log gives a message's start position only.) The messages at a
position message-deviations.tsv records for the module (module, line:column, reason; the orchestrator adds its rows)
are left out on both sides; exact alternate message pairs in message-alternates.tsv (workspace, project, module, level,
line:column, first, second, reason) match one-for-one only for that workspace and project pin from
LEAP/inputs.txt (failing closed when unknown), at that exact severity, position and text. A module with a row for its workspace at
another project pin alone is not compatible, whatever its messages: the row is to be renewed or removed when the pin moves. OUT gets
one row per module: {module, messagesCompatible, firstMessageDifference}; a module STOCK has no row of is not compatible."""
import json, re, sys
from pathlib import Path

def stock(lean_path, modules, out):
    dirs = [Path(d) for d in Path(lean_path).read_text().strip().split(':') if d]
    with open(out, 'w') as f:
        for module in Path(modules).read_text().split():
            rel = Path(*module.split('.')).with_suffix('.trace')
            trace = next((d / rel for d in dirs if (d / rel).is_file()), None)
            if trace is None:
                continue
            log = [{'level': e['level'], 'message': e['message']} for e in json.loads(trace.read_text()).get('log', [])
                   if e['level'] in ('info', 'warning', 'error')]
            f.write(json.dumps({'module': module, 'messages': log}) + '\n')

# Stock's message: `FILE:LINE:COL: TEXT` with its level beside it.
STOCK = re.compile(r'(?s)[^\n]*?\.lean:(\d+):(\d+): (.*)')
# leap's: a header `LINE:COL[-LINE:COL]: SEVERITY[(NAME)]: TEXT`, the lines up to the next header its text.
LEAP = re.compile(r'(\d+):(\d+)(?:-\d+:\d+)?: (info|warning|error)(?:\([^)]*\))?: ?(.*)')

def stock_messages(entries):
    return [(e['level'], int(m[1]), int(m[2]), m[3].strip()) if (m := STOCK.match(e['message']))
            else (e['level'], None, None, e['message'].strip()) for e in entries]

def leap_messages(path):
    msgs = []
    for line in (path.read_text() if path.is_file() else '').splitlines():
        if m := LEAP.fullmatch(line):
            msgs.append([m[3], int(m[1]), int(m[2]), m[4]])
        elif msgs:
            msgs[-1][3] += '\n' + line
        else:
            msgs.append(['info', None, None, line])
    return [(s, l, c, t.strip()) for s, l, c, t in msgs]

def deviations(path=Path(__file__).with_name('message-deviations.tsv')):
    """The positions message-deviations.tsv records, by module."""
    out = {}
    for line in path.read_text().splitlines():
        module, position, _reason = line.split('\t', 2)
        row, col = position.split(':')
        out.setdefault(module, set()).add((int(row), int(col)))
    return out

def build_identity(leap):
    """(Workspace, Project) from LEAP/inputs.txt, or (None, None) when missing or incomplete (fail closed)."""
    path = Path(leap) / 'inputs.txt'
    if not path.is_file():
        return None, None
    inputs = {}
    for line in path.read_text().splitlines():
        if ' ' in line:
            k, v = line.split(' ', 1)
            inputs[k] = v.strip()
    workspace, project = inputs.get('Workspace'), inputs.get('Project')
    if not workspace or not project or workspace == 'none' or project == 'none':
        return None, None
    return workspace, project

def alternates(path=Path(__file__).with_name('message-alternates.tsv')):
    """Exact alternate message pairs message-alternates.tsv records, keyed by (workspace, project, module)."""
    out = {}
    if not path.is_file():
        return out
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        workspace, project, module, level, position, first, second, _reason = line.split('\t', 7)
        if not workspace or not project or not module:
            raise ValueError(f'missing workspace/project/module in {path}')
        if level not in ('info', 'warning', 'error'):
            raise ValueError(f'invalid message level {level!r} in {path}')
        row, col = position.split(':')
        if not first or not second:
            raise ValueError(f'empty alternate message text in {path}')
        out.setdefault((workspace, project, module), []).append(
            ((level, int(row), int(col), first), (level, int(row), int(col), second))
        )
    return out

def outdated(alternate_rows, workspace, project, module):
    """What is wrong with the rows `alternate_rows` has for `module` of `workspace`, none of them for the pin `project`; None if nothing is."""
    pins = sorted(p for w, p, m in alternate_rows if (w, m) == (workspace, module))
    if not project or not pins or project in pins:
        return None
    return f'message-alternates.tsv has {module} of {workspace} at {", ".join(pins)}, and the build is of {project}: renew or remove the row'

def canonical(msgs):
    """`msgs` with each run of consecutive messages at one position sorted, which makes the run a multiset."""
    out, run = [], []
    for m in msgs:
        if run and (m[1] is None or m[1:3] != run[0][1:3]):
            out += sorted(run)
            run = []
        if m[1] is None:
            out.append(m)
        else:
            run.append(m)
    return out + sorted(run)

def _replace_n(msgs, old, new, count):
    if count <= 0:
        return msgs
    out = []
    for m in msgs:
        if count > 0 and m == old:
            out.append(new)
            count -= 1
        else:
            out.append(m)
    return out

def difference(theirs, ours, deviated=frozenset(), alternate_pairs=()):
    """The first difference of the messages `ours` from stock's `theirs` outside the positions `deviated`, allowing
    one-for-one exact matches from `alternate_pairs`, None when they agree."""
    kept = lambda msgs: [m for m in msgs if (m[1], m[2]) not in deviated]
    a, b = canonical(kept(theirs)), canonical(kept(ours))
    if a == b:
        return None
    if alternate_pairs:
        norm = list(b)
        for first, second in alternate_pairs:
            to_first = min(max(0, a.count(first) - norm.count(first)), max(0, norm.count(second) - a.count(second)))
            norm = _replace_n(norm, second, first, to_first)
            to_second = min(max(0, a.count(second) - norm.count(second)), max(0, norm.count(first) - a.count(first)))
            norm = _replace_n(norm, first, second, to_second)
        if a == canonical(norm):
            return None
    show = lambda m: None if m is None else f'{m[0]}: {m[1]}:{m[2]}: {m[3][:300]}'
    i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
    return {'index': i, 'stock': show(a[i] if i < len(a) else None), 'leap': show(b[i] if i < len(b) else None),
            'counts': [len(a), len(b)]}

def compare(stock_file, leap, out):
    theirs = {r['module']: stock_messages(r['messages']) for r in map(json.loads, Path(stock_file).read_text().splitlines())}
    deviated = deviations()
    alt_map = alternates()
    workspace, project = build_identity(leap)
    rows = {}
    for build in ('dependencies', 'build'):
        status = Path(leap) / '.lake/leap' / build / 'status.jsonl'
        if status.is_file():
            for line in status.read_text().splitlines():
                r = json.loads(line)
                rows[r['module']] = (r, status.parent / f'{r["module"]}.messages')
    # What only plugins need in a cold build (bench/file-build/mathlib-cold/mathlib-cold.sh) is not compared with stock.
    plugins = Path(leap) / 'plugins.jsonl'
    if plugins.is_file():
        for line in plugins.read_text().splitlines():
            del rows[json.loads(line)['module']]
    with open(out, 'w') as f:
        for module, (r, messages) in rows.items():
            if r['status'] != 'built':
                continue
            ours = leap_messages(messages)
            pairs = alt_map.get((workspace, project, module), ()) if workspace and project else ()
            diff = difference(theirs[module], ours, deviated.get(module, set()), pairs) if module in theirs \
                else 'stock has no messages of the module'
            diff = outdated(alt_map, workspace, project, module) or diff
            f.write(json.dumps({'module': module, 'messagesCompatible': diff is None, 'firstMessageDifference': diff}) + '\n')

if __name__ == '__main__':
    match sys.argv[1:]:
        case ['stock', lean_path, modules, out]: stock(lean_path, modules, out)
        case ['compare', stock_file, leap, out]: compare(stock_file, leap, out)
        case _: sys.exit('usage: compare-messages.py stock LEAN_PATH MODULES OUT | compare STOCK LEAP OUT')
