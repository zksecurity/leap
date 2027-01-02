#!/usr/bin/env python3
"""run.py OUT --seed N [--files K] [--generator NAME]: files of random declarations, elaborated by stock Lean and by leap, which have to print the same.

A generator is a module of this directory (generators, below): its `declarations(random, n)` gives a file's prelude and N declarations, the same for the
same seed, its `COMPONENT` names the part of leap they are about, and its docstring says what they try. Each run makes K files of every generator from the
seed N. The files are elaborated by leap's release build of this checkout (leap/target/release) on its published toolchain set (bench/leap-toolchain.sh),
with the native library of the two, which is made first if there is none (leap/native.sh), and by elan's Lean of the version that leap is built for
(leap/lean-meta/lean-toolchain).

What is compared are the messages (`--json`): position, severity and text, line by line, and beside them the exit status. In the text metavariables and unnamed
variables are numbered by their first place in the message, and the module's own name within private names and macro scopes is left out, as the two count and name these
apart. What leap says on stderr about a slow file before it is done is no part of it.

accepted.json lists the differences that stay, each with its reason: a component, and a regular expression for stock's lines, a line `=>`, and leap's lines
in their place, so that a group can bind the one to the other. Lines beside such a difference count as ever, and an exit status is never accepted.

A file with a difference is cut down to declarations that still make one, as it can depend on what was elaborated before, and written to
OUT/GENERATOR-I.lean. OUT/differences.jsonl has a line for each: `component`, `seed`, `file`, `declaration` (what is left of the file after the prelude),
and `stock` and `leap`, the lines that each prints in the other's place. The exit status is 0 with differences too, and another one when the comparison
itself did not work: a program that is missing or doesn't answer `#check Nat`, a prelude that stock says something about, a stock that crashes, isn't done
in time, or fails without an error message."""
import argparse
from collections import defaultdict
import concurrent.futures
import dataclasses
import difflib
import importlib
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
GENERATORS = ['instances', 'universes', 'matches', 'macros', 'views', 'conversion', 'compiled_names', 'simprocs', 'tactics']
DECLARATIONS = 100
TIMEOUT = 300
JOBS = 4
COUNTED = re.compile(r'(\?u|\?m|\b_fvar|\b_uniq)\.(\d+)')


class NoComparison(Exception):
    """The comparison did not work, whatever leap does."""


class Side:
    """Stock Lean or leap: a command that elaborates the file named last, and its environment."""

    def __init__(self, command: list[str], env: dict[str, str]):
        self.command, self.env = command, env


def sides(work: Path) -> tuple[Side, Side]:
    """Stock and leap for files in WORK, leap with a home of its own there, which has nothing but its toolchain set."""
    toolchain = (REPO / 'leap/lean-meta/lean-toolchain').read_text().strip()
    (work / 'lean-toolchain').write_text(toolchain + '\n')
    name = toolchain.replace('/', '--').replace(':', '---')
    elan = Path(os.environ.get('ELAN_HOME', Path.home() / '.elan'))
    published = subprocess.run(['bash', REPO / 'bench/leap-toolchain.sh', REPO], check=True, stdout=subprocess.PIPE, text=True).stdout.strip()
    installed = work / 'home/.cache/leap/toolchains'
    installed.mkdir(parents=True)
    (installed / name).symlink_to(published)
    # Started as `lean`, leap takes Lean's options.
    (work / 'lean').symlink_to(REPO / 'leap/target/release/leap-elab')
    env = {k: v for k, v in os.environ.items() if not k.startswith(('LEAP_', 'LEAN_'))}
    # leap's native library is one of this program and this toolchain set. leap would make it at its first start, which can take longer than a file may.
    subprocess.run(['bash', REPO / 'leap/native.sh'], check=True, env=env | {'LEAP_TOOLCHAIN': published}, stdout=sys.stderr)
    return (Side([str(elan / 'toolchains' / name / 'bin/lean'), '--json'], env),
            Side([str(work.resolve() / 'lean'), '--json'], env | {'HOME': str(work.resolve() / 'home'), 'ELAN_HOME': str(elan), 'LEAP_NO_UPDATE_CHECK': '1'}))


@dataclasses.dataclass
class Result:
    """What a side made of a file: the lines of its messages, whether one is an error, how it ended, and what it said on stderr."""
    lines: list[str]
    error: bool
    ended: str
    stderr: str

    def failed(self) -> bool:
        """Whether it didn't end as Lean does: with 0, or with 1 after an error message."""
        return self.ended != ('exit status 1' if self.error else 'exit status 0')


def shown(text: str, module: str) -> str:
    """A message's text without what the two count and name apart: variables by their first place, and MODULE's name."""
    seen: dict[str, dict[str, int]] = defaultdict(dict)

    def number(found: re.Match[str]) -> str:
        kind, n = found.groups()
        return f'{kind}.{seen[kind].setdefault(n, len(seen[kind]) + 1)}'
    own = rf'(?:{re.escape(module)}|_stdin|_unknown)'
    text = re.sub(rf'\b_private\.{own}\.0\b', '_private', COUNTED.sub(number, text))
    return re.sub(rf'_@\.{own}\.\d+\._hygCtx', '_@._hygCtx', text)


def elaborate(side: Side, file: Path) -> Result:
    try:
        run = subprocess.run([*side.command, file.name], cwd=file.parent, env=side.env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, errors='replace',
                             timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return Result([], False, f'not done after {TIMEOUT} s', '')
    lines, error = [], False
    for row in run.stdout.splitlines():
        try:
            message = json.loads(row)
            head = f'{message["pos"]["line"]}:{message["pos"]["column"]}: {message["severity"]}:'
            text = message['caption'] + message['data']
        except (ValueError, KeyError, TypeError):
            # Not a message: what a program of the file printed itself.
            lines.append(row)
            continue
        error = error or message['severity'] == 'error'
        lines += [head, *shown(text, file.stem).split('\n')]
    ended = f'exit status {run.returncode}' if run.returncode >= 0 else f'ended by signal {-run.returncode}'
    return Result(lines, error, ended, run.stderr)


Change = tuple[str, str]


class Case:
    """A file's prelude and declarations, and how to compare a part of them."""

    def __init__(self, name: str, prelude: str, declarations: list[str], accepted: list[dict[str, str]], work: Path, both: tuple[Side, Side]):
        self.name, self.prelude, self.declarations, self.accepted, self.work, self.both, self.runs = name, prelude, declarations, accepted, work, both, 0

    def changes(self, declarations: list[str]) -> list[Change]:
        """The lines that stock and leap print in each other's place for these declarations, without the accepted ones."""
        self.runs += 1
        file = self.work / f'{self.name}_{self.runs}.lean'
        # leap answers a file it has seen from its cache.
        file.write_text('\n'.join([self.prelude, *declarations, f'-- {os.getpid()} {self.runs}', '']))
        with concurrent.futures.ThreadPoolExecutor(2) as pool:
            stock, leap = pool.map(lambda side: elaborate(side, file), self.both)
        file.unlink()
        if stock.failed():
            raise NoComparison(f'{file.name}: stock: {stock.ended}: {stock.stderr[-300:]}')
        blocks = difflib.SequenceMatcher(None, stock.lines, leap.lines, autojunk=False).get_opcodes()
        rests = [self.without_accepted(stock.lines[a:b], leap.lines[c:d]) for kind, a, b, c, d in blocks if kind != 'equal']
        changes = [('\n'.join(s), '\n'.join(l)) for s, l in rests if s or l]
        if leap.ended != stock.ended or leap.failed():
            changes.append((stock.ended, '\n'.join([leap.ended, *leap.stderr[-1000:].splitlines()])))
        return changes

    def without_accepted(self, stock: list[str], leap: list[str]) -> tuple[list[str], list[str]]:
        """The lines without the accepted differences that they begin with."""
        while stock and leap:
            found = next(((i, j) for i in range(1, len(stock) + 1) for j in range(len(leap), 0, -1)
                          if any(re.fullmatch(x['lines'], '\n'.join([*stock[:i], '=>', *leap[:j]])) for x in self.accepted)), None)
            if found is None:
                break
            stock, leap = stock[found[0]:], leap[found[1]:]
        return stock, leap

    def reduced(self) -> list[str]:
        """The declarations without those that a difference doesn't need, taken out in ever smaller parts."""
        kept, part = self.declarations, max(1, len(self.declarations) // 2)
        while True:
            i = 0
            while i < len(kept):
                rest = kept[:i] + kept[i + part:]
                if rest and self.changes(rest):
                    kept = rest
                else:
                    i += part
            if part == 1:
                return kept
            part = max(1, part // 2)


def check(generator: str, i: int, seed: int, accepted: list[dict[str, str]], out: Path, work: Path, both: tuple[Side, Side]) -> dict[str, str | int] | None:
    """The line of differences.jsonl for the generator's file I, if stock and leap differ on it."""
    module = importlib.import_module(generator)
    prelude, declarations = module.declarations(random.Random(f'{seed}/{i}'), DECLARATIONS)
    case = Case(f'{generator}{i}', prelude, declarations, [x for x in accepted if x['component'] == module.COMPONENT], work, both)
    if not case.changes(declarations):
        return None
    kept = case.reduced()
    # A difference that does not come every time is one of the whole file.
    changes = case.changes(kept) or [('', 'a difference that did not come again')]
    file = f'{generator}-{i}.lean'
    (out / file).write_text('\n'.join([prelude, *kept, '']))
    return {'component': module.COMPONENT, 'seed': seed, 'file': file, 'declaration': '\n'.join(kept),
            'stock': '\n'.join(s for s, _ in changes), 'leap': '\n'.join(l for _, l in changes)}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('out', type=Path)
    parser.add_argument('--seed', type=int, required=True)
    parser.add_argument('--files', type=int, default=40, choices=range(1, 100000), metavar='K')
    parser.add_argument('--generator', choices=GENERATORS, action='append')
    args = parser.parse_args()
    sys.path.insert(0, str(HERE))
    generators = list(dict.fromkeys(args.generator or GENERATORS))
    accepted = json.loads((HERE / 'accepted.json').read_text())
    args.out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out, prefix='work-') as directory, concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        work = Path(directory)
        both = sides(work)
        probe = work / 'probe.lean'
        probe.write_text('#check Nat\n')
        for name, side in zip(('stock', 'leap'), both):
            if (r := elaborate(side, probe)).lines != ['1:0: information:', 'Nat : Type'] or r.failed():
                raise NoComparison(f'{name} does not answer: {r.ended}: {r.lines[:3]} {r.stderr[-300:]}')
        for generator in generators:
            file = work / f'{generator}.lean'
            file.write_text(importlib.import_module(generator).declarations(random.Random(0), 0)[0] + '\n')
            if (r := elaborate(both[0], file)).lines or r.failed():
                raise NoComparison(f'{generator}: stock on the prelude: {r.ended}: {r.lines[:6]} {r.stderr[-300:]}')
        runs = [(generator, i) for generator in generators for i in range(args.files)]
        found = [d for d in pool.map(lambda run: check(*run, args.seed, accepted, args.out, work, both), runs) if d]
    (args.out / 'differences.jsonl').write_text(''.join(json.dumps(d, ensure_ascii=False) + '\n' for d in found))
    for d in found:
        print(f'{d["component"]}: {args.out / str(d["file"])}')
    print(f'{len(runs)} files of {DECLARATIONS} declarations, {len(found)} with a difference')
    return 0


if __name__ == '__main__':
    sys.exit(main())
