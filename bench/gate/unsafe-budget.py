"""bench/gate/unsafe-budget.py check BASE HEAD | lower BASE HEAD | seed: the ratchet on Rust `unsafe` in the elaborator's
crates (BASE and HEAD commits of the working directory's repository).

bench/gate/unsafe-budget.tsv holds, per Rust file under elab/ (but the generated elab/lean-rt/src/views.rs), the
number of its `unsafe` sites and of its raw-object idioms (`inc(`, `dec(`, `as O`, `.raw()`, `from_raw(`, `ctor_get(`),
in code (comments do not count): FILE, UNSAFE, IDIOMS, tab-separated. A file not in it has a budget of 0 and 0; a file at
0 and 0 leaves it. The budget is BASE's table (main's, which only the orchestrator edits, on main): a branch's own edits
to it do not count.

check: exits 1 naming each file of HEAD whose count is above its budget at BASE (land refuses the landing).
lower: prints the table as BASE's, with the budget of each file whose count HEAD lowered below BASE's count lowered to
it, files at 0 removed (land commits it when it changes). A budget above BASE's count (one the orchestrator raised ahead
of the code) stays unless HEAD itself lowers the count; budgets are never raised this way.
seed: writes the table from the working tree's counts.
"""
import re
import subprocess
import sys
from pathlib import Path

TABLE = 'bench/gate/unsafe-budget.tsv'
EXEMPT = {'elab/lean-rt/src/views.rs', 'leap/lean-rt/src/views.rs'}
UNSAFE = re.compile(r'\bunsafe\b')
IDIOMS = re.compile(r'(?<!>::)\binc\(|(?<!>::)\bdec\(|\bas O\b|\.raw\(\)|\bfrom_raw\(|\bctor_get\(')


def crate_dir(rev=None):
    if rev:
        return 'leap' if subprocess.run(['git', 'cat-file', '-e', f'{rev}:leap/Cargo.toml'],
                                        capture_output=True).returncode == 0 else 'elab'
    return 'leap' if Path('leap/Cargo.toml').is_file() else 'elab'


def lookup_budget(budget, path):
    if path in budget:
        return budget[path]
    if path.startswith('leap/'):
        return budget.get('elab/' + path[len('leap/'):], (0, 0))
    if path.startswith('elab/'):
        return budget.get('leap/' + path[len('elab/'):], (0, 0))
    return (0, 0)


# Comments, raw and plain string literals and character literals, matched left to right so that each starts where it
# really starts (a plain string ending in `r"` opens no raw string; `'"'` opens no string); a lifetime `'a` stays code.
LITERALS = re.compile('|'.join([r'//[^\n]*', r'/\*.*?\*/', r'(?<!\w)b?r(#*)".*?"\1', r'"(?:\\.|[^"\\])*"',
                                 r"'(?:\\.|[^'\\])'"]), re.S)


def code(text):
    """TEXT without its comments and the contents of its string and character literals."""
    return LITERALS.sub(lambda m: ' ' if m.group(0).startswith('/') else '""', text)


def tally(sources):
    """Each file's counts, of SOURCES (path, text) pairs, for the files that have any."""
    out = {}
    for f, text in sources:
        if f in EXEMPT:
            continue
        c = code(text)
        u, i = len(UNSAFE.findall(c)), len(IDIOMS.findall(c))
        if u or i:
            out[f] = (u, i)
    return out


def counts():
    """The working tree's counts."""
    crate = crate_dir()
    files = subprocess.run(['git', 'ls-files', '-z', f'{crate}/**.rs', f'{crate}/*.rs'], capture_output=True, text=True,
                           check=True).stdout.split('\0')
    return tally((f, Path(f).read_text(errors='replace')) for f in sorted(set(files)) if f and Path(f).is_file())


def counts_at(rev):
    """REV's counts."""
    crate = crate_dir(rev)
    files = [f for f in subprocess.run(['git', 'ls-tree', '-r', '-z', '--name-only', rev, '--', crate], capture_output=True,
                                       text=True, check=True).stdout.split('\0') if f.endswith('.rs')]
    batch = subprocess.run(['git', 'cat-file', '--batch'], input=''.join(f'{rev}:{f}\n' for f in files).encode(),
                           capture_output=True, check=True).stdout
    sources, pos = [], 0
    for f in files:
        header_end = batch.index(b'\n', pos)
        size = int(batch[pos:header_end].split()[2])
        sources.append((f, batch[header_end + 1:header_end + 1 + size].decode(errors='replace')))
        pos = header_end + 1 + size + 1
    return tally(sources)


def parse(text):
    table = {}
    for line in text.splitlines():
        if line.strip():
            f, u, i = line.split('\t')
            table[f] = (int(u), int(i))
    return table


def base(rev):
    r = subprocess.run(['git', 'show', f'{rev}:{TABLE}'], capture_output=True, text=True)
    return parse(r.stdout) if r.returncode == 0 else {}


def render(table):
    return ''.join(f'{f}\t{u}\t{i}\n' for f, (u, i) in sorted(table.items()) if u or i)


def write(table):
    Path(TABLE).write_text(render(table))


def main():
    mode = sys.argv[1]
    if mode == 'seed':
        write(counts())
        return
    budget, now = base(sys.argv[2]), counts_at(sys.argv[3])
    if mode == 'check':
        over = [(f, now[f], lookup_budget(budget, f)) for f in sorted(now)
                if now[f][0] > lookup_budget(budget, f)[0] or now[f][1] > lookup_budget(budget, f)[1]]
        for f, (u, i), (bu, bi) in over:
            print(f'  {f}: {u} unsafe sites (budget {bu}), {i} raw-object idioms (budget {bi})')
        sys.exit(1 if over else 0)
    if mode == 'lower':
        before = counts_at(sys.argv[2])
        head_crate = crate_dir(sys.argv[3])
        lowered = {}
        for f, (bu, bi) in budget.items():
            head_f = f
            if head_crate == 'leap' and f.startswith('elab/'):
                head_f = 'leap/' + f[len('elab/'):]
            elif head_crate == 'elab' and f.startswith('leap/'):
                head_f = 'elab/' + f[len('leap/'):]
            (u, i), (pu, pi) = now.get(head_f, (0, 0)), before.get(f, (0, 0))
            lowered[head_f] = (min(bu, u) if u < pu else bu, min(bi, i) if i < pi else bi)
        sys.stdout.write(render(lowered))
        return
    sys.exit(f'unsafe-budget.py: unknown mode {mode}')


main()
