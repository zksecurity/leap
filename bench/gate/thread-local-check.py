#!/usr/bin/env python3
"""bench/gate/thread-local-check.py check [BASE] HEAD | seed: audit ratchet for non-test `thread_local!` under `leap/` and `kernel/`.

Lean tasks run on cooperative fibers multiplexed onto one OS thread (`leap/lean-rt/src/tasks/`). Any `thread_local!`
that carries per-fiber state (active scope, exception, C-ABI callback context, options, hygiene, stack bounds, etc.)
must be saved and restored on every fiber switch (`tasks/mod.rs:swap_context` or `Host::switch_task`); otherwise two
fibers interleaved on one thread corrupt each other's state.

bench/gate/thread-locals.tsv lists every non-test `thread_local!` static under `leap/` and `kernel/` as tab-separated:

  FILE    NAME    CLASS    SWAP    REASON

after `#` header comments.
- FILE: repo-relative path under `leap/` or `kernel/`.
- NAME: `STATIC` for a module-level `thread_local!`, or `fn_name::STATIC` when declared inside a function.
- CLASS: `per-thread` or `per-fiber`.
- SWAP: `-` for `per-thread`, or the swap site (e.g. `tasks/mod.rs:swap_context`, `lean_meta.rs:TaskContext::exchange`)
  for `per-fiber`.
- REASON: non-empty, non-TODO explanation of why the static is safe per-thread or how it is isolated per-fiber.

check: exits 1 when HEAD's non-test `thread_local!` statics under `leap/` and `kernel/` differ from HEAD's
`bench/gate/thread-locals.tsv` (unlisted or stale entries, duplicate rows, bad class/swap columns, or placeholder
`TODO` values). Accepts `check HEAD` or `check BASE HEAD`.
seed: updates `bench/gate/thread-locals.tsv` from the working tree while preserving existing rows and `#` comments
(new statics receive `TODO` placeholders that `check` rejects until audited).
"""
from __future__ import annotations

from pathlib import Path
import re
import subprocess
import sys

TABLE = 'bench/gate/thread-locals.tsv'
ROOTS = ('leap', 'kernel')
VALID_CLASSES = ('per-thread', 'per-fiber')

# Comments, raw/plain string literals, and character literals (same lexical stripping as thread-scope-check.py).
LITERALS = re.compile('|'.join([
    r'//[^\n]*',
    r'/\*.*?\*/',
    r'(?<!\w)b?r(#*)".*?"\1',
    r'"(?:\\.|[^"\\])*"',
    r"'(?:\\.|[^'\\])'",
]), re.S)

TEST_ATTR = re.compile(
    r'#\s*\[\s*(?:test|cfg\s*\(\s*(?:test|all\s*\([^)]*\btest\b[^)]*\))\s*\))\s*\]'
)
TOKENS = re.compile(
    r'#\s*\[\s*(?:test|cfg\s*\(\s*(?:test|all\s*\([^)]*\btest\b[^)]*\))\s*\))\s*\]'
    r'|\b(?:(?:std|core)\s*::\s*)?thread_local!\s*(?=[{([ ])'
    r'|\bfn\s+(\w+)'
    r'|\bmod\s+\w+\b'
    r'|[{}();\[\]]'
)
STATIC_DECL = re.compile(
    r'(?:^|[;{}])\s*(?:#\s*\[[^\]]*\]\s*)*(?:pub(?:\s*\([^)]*\))?\s+)?static\s+([A-Za-z_][A-Za-z0-9_]*)\s*:',
    re.S,
)


def code(text: str) -> str:
    """TEXT without comments and literal contents, preserving byte/char offsets."""
    def blank(m: re.Match[str]) -> str:
        s = m.group(0)
        return re.sub(r'[^\n]', ' ', s) if s.startswith('/') else s[0] + ' ' * (len(s) - 2) + s[-1]
    return LITERALS.sub(blank, text)


def extract_block_statics(block: str) -> list[str]:
    """Return every static name declared at top level inside a `thread_local! { ... }` block."""
    # Mask nested `{ ... }`, `( ... )`, `[ ... ]` (initializer expressions) so inner `static` items aren't matched,
    # while keeping `pub(...)` and `#[...]` visible to STATIC_DECL.
    out: list[str] = []
    i = 0
    n = len(block)
    while i < n:
        # Match one top-level static declaration ending at `;` at brace/paren/bracket depth 0.
        m = re.match(
            r'\s*(?:#\s*\[[^\]]*\]\s*)*(?:pub(?:\s*\([^)]*\))?\s+)?static\s+([A-Za-z_][A-Za-z0-9_]*)\s*:',
            block[i:],
            re.S,
        )
        if m:
            out.append(m.group(1))
            i += m.end()
        # Advance to the next top-level `;`.
        depth = 0
        while i < n:
            ch = block[i]
            if ch in '([{':
                depth += 1
            elif ch in ')]}':
                depth = max(0, depth - 1)
            elif ch == ';' and depth == 0:
                i += 1
                break
            i += 1
    return out


def statics_in(text: str) -> list[str]:
    """List every non-test `thread_local!` static name (`STATIC` or `fn_name::STATIC`) in TEXT."""
    c = code(text)
    if 'thread_local!' not in c:
        return []

    test_spans: list[tuple[int, int]] = []
    fn_spans: list[tuple[int, int, str]] = []
    tl_blocks: list[tuple[int, int, bool]] = []  # (start_of_open_delim, end_after_close_delim, is_test)

    # stack entries: (start_idx, fn_name_or_None, is_test_block, is_tl_block, open_char)
    stack: list[tuple[int, str | None, bool, bool, str]] = []
    pending_fn: str | None = None
    pending_test = False
    pending_tl = False
    nest = 0  # depth inside () or [] outside a thread_local! header

    for m in TOKENS.finditer(c):
        t = m.group(0)
        if pending_tl and t in '{([':
            stack.append((m.start(), None, pending_test, True, t))
            pending_tl = False
            pending_fn = None
            pending_test = False
            continue
        if t in '([':
            nest += 1
        elif t in ')]':
            if stack and stack[-1][3] and ((stack[-1][4] == '(' and t == ')') or (stack[-1][4] == '[' and t == ']')):
                start, _, is_test, _, _ = stack.pop()
                tl_blocks.append((start, m.end(), is_test))
            else:
                nest = max(0, nest - 1)
        elif nest == 0 and TEST_ATTR.fullmatch(t):
            pending_test = True
        elif nest == 0 and 'thread_local!' in t:
            pending_tl = True
        elif nest == 0 and m.group(1):
            pending_fn = m.group(1)
        elif nest == 0 and t.startswith('mod'):
            pending_fn = None
        elif t == '{':
            stack.append((m.start(), pending_fn, pending_test, False, '{'))
            pending_fn = None
            pending_test = False
        elif t == ';' and nest == 0:
            pending_fn = None
            pending_test = False
            pending_tl = False
        elif t == '}' and stack:
            start, name, is_test, is_tl, _ = stack.pop()
            if is_tl:
                tl_blocks.append((start, m.end(), is_test))
            elif is_test:
                test_spans.append((start, m.end()))
            elif name:
                fn_spans.append((start, m.end(), name))

    found: list[str] = []
    for start, end, is_test in tl_blocks:
        if is_test or any(a <= start < b for a, b in test_spans):
            continue
        inside = [(b - a, name) for a, b, name in fn_spans if a <= start < b]
        enclosing = min(inside)[1] if inside else None
        inner = c[start + 1:end - 1]
        for sname in extract_block_statics(inner):
            found.append(f'{enclosing}::{sname}' if enclosing else sname)
    return found


def rust_files(rev: str | None = None) -> list[str]:
    if rev:
        names = subprocess.run(
            ['git', 'ls-tree', '-r', '-z', '--name-only', rev, '--', *ROOTS],
            capture_output=True, text=True, check=True,
        ).stdout.split('\0')
    else:
        names = subprocess.run(
            ['git', 'ls-files', '-z', '--', *ROOTS],
            capture_output=True, text=True, check=True,
        ).stdout.split('\0')
    return sorted(
        f for f in names
        if f.endswith('.rs') and '/tests/' not in f and '/benches/' not in f
    )


def collect(sources: list[tuple[str, str]]) -> set[tuple[str, str]]:
    out: set[tuple[str, str]] = set()
    for path, text in sources:
        if 'thread_local!' not in text:
            continue
        for name in statics_in(text):
            out.add((path, name))
    return out


def working_tree() -> set[tuple[str, str]]:
    return collect([(f, Path(f).read_text(errors='replace')) for f in rust_files() if Path(f).is_file()])


def at(rev: str) -> set[tuple[str, str]]:
    files = rust_files(rev)
    if not files:
        return set()
    batch = subprocess.run(
        ['git', 'cat-file', '--batch'],
        input=''.join(f'{rev}:{f}\n' for f in files).encode(),
        capture_output=True, check=True,
    ).stdout
    sources: list[tuple[str, str]] = []
    pos = 0
    for f in files:
        header_end = batch.index(b'\n', pos)
        size = int(batch[pos:header_end].split()[2])
        sources.append((f, batch[header_end + 1:header_end + 1 + size].decode(errors='replace')))
        pos = header_end + 1 + size + 1
    return collect(sources)


def parse_table(text: str) -> tuple[dict[tuple[str, str], tuple[str, str, str]], list[str], list[str]]:
    """Parse TABLE into (entries[(file, name)] = (cls, swap, reason), comments, format_errors)."""
    entries: dict[tuple[str, str], tuple[str, str, str]] = {}
    comments: list[str] = []
    errors: list[str] = []
    for lineno, raw in enumerate(text.splitlines(), 1):
        if raw.startswith('#') or not raw.strip():
            comments.append(raw)
            continue
        parts = raw.split('\t')
        if len(parts) != 5:
            errors.append(f'  {TABLE}:{lineno}: expected 5 tab-separated columns (FILE, NAME, CLASS, SWAP, REASON)')
            continue
        f, name, cls, swap, reason = (p.strip() for p in parts)
        if cls not in VALID_CLASSES:
            errors.append(f'  {TABLE}:{lineno}: {f} {name} invalid class {cls!r} (expected per-thread or per-fiber)')
            continue
        if cls == 'per-thread' and swap != '-':
            errors.append(f'  {TABLE}:{lineno}: {f} {name} is per-thread so SWAP must be "-" (got {swap!r})')
            continue
        if cls == 'per-fiber' and (not swap or swap == '-' or swap.upper().startswith('TODO')):
            errors.append(f'  {TABLE}:{lineno}: {f} {name} is per-fiber and must name where it is swapped')
            continue
        if not reason or reason.upper().startswith('TODO'):
            errors.append(f'  {TABLE}:{lineno}: {f} {name} needs a non-TODO reason')
            continue
        key = (f, name)
        if key in entries:
            errors.append(f'  {TABLE}:{lineno}: duplicate entry for {f} {name}')
            continue
        entries[key] = (cls, swap, reason)
    return entries, comments, errors


def render(keys: set[tuple[str, str]], old_entries: dict[tuple[str, str], tuple[str, str, str]], comments: list[str]) -> str:
    rows = []
    for key in sorted(keys):
        cls, swap, reason = old_entries.get(key, ('per-thread', '-', 'TODO: audit per-thread vs per-fiber isolation'))
        rows.append(f'{key[0]}\t{key[1]}\t{cls}\t{swap}\t{reason}')
    return '\n'.join(comments + rows) + '\n'


def main() -> int:
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    mode = sys.argv[1]
    if mode == 'seed':
        old_text = Path(TABLE).read_text() if Path(TABLE).is_file() else (
            '# bench/gate/thread-locals.tsv: audit table of every non-test `thread_local!` static under `leap/` and `kernel/`.\n'
            '# Columns (tab-separated): FILE, NAME, CLASS (per-thread|per-fiber), SWAP (- or swap site), REASON.\n'
        )
        old_entries, comments, _ = parse_table(old_text)
        Path(TABLE).write_text(render(working_tree(), old_entries, comments))
        return 0
    if mode != 'check' or len(sys.argv) not in (3, 4):
        sys.exit('thread-local-check.py: usage: check [BASE] HEAD | seed')
    head = sys.argv[-1]
    shown = subprocess.run(['git', 'show', f'{head}:{TABLE}'], capture_output=True, text=True)
    if shown.returncode != 0:
        print(f'missing {TABLE} at {head}', file=sys.stderr)
        return 1
    entries, _, errors = parse_table(shown.stdout)
    now = at(head)
    problems: list[str] = list(errors)
    for key in sorted(now - set(entries)):
        problems.append(f'  {key[0]} {key[1]} (unlisted thread_local! static)')
    for key in sorted(set(entries) - now):
        problems.append(f'  {key[0]} {key[1]} (stale entry in {TABLE}; remove it)')
    if problems:
        print(f'non-test thread_local! statics under leap/ and kernel/ differ from {TABLE}:', file=sys.stderr)
        print('\n'.join(problems), file=sys.stderr)
        print(
            'Every non-test thread_local! under leap/ and kernel/ must be audited in bench/gate/thread-locals.tsv as either\n'
            'per-thread (safe across fiber switches) or per-fiber (swapped in swap_context or Host::switch_task).',
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
