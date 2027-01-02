#!/usr/bin/env python3
"""lean-drift.py: detect Lean-version drift in leap's native replacements, views, ports and options.

Commands:
  list VER_A VER_B [--rev REV] [--src-a DIR] [--src-b DIR] [--tsv]
      List every drifting or unresolved item between VER_A and VER_B:
        - override:   overrides.list entries, string-registered .over* overrides (lean_meta/ and
                      lean-rt/src/prims/), externs.rs registrations, and register() tables
        - view:       views.list structures and inductives
        - port:       Lean files cited in leap/src comments or added in bench/gate/lean-ports.tsv
        - cited:      Lean declarations cited in leap/src doc comments (`///` / `//!`)
        - option:     register_builtin_option entries referenced as string literals in leap/src
        - unresolved: overrides or views that resolve to no declaration in either Lean version
                      (e.g. C-only externs or generated constructors; never silently skipped)

  check BASE HEAD [--src-root DIR] [--install]
      Landing guard (bench/gate/landing-guards.sh). Exits 0 immediately when HEAD, BASE, and merge
      parents of merge commits targeting HEAD's toolchain in BASE..HEAD all target the same Lean
      version (leap/lean-meta/lean-toolchain), so ordinary PRs incur almost no cost and need no
      toolchains installed. On a toolchain bump or cross-version merge, requires:
        1. Every drifting or unresolved item for each (other_ver, target_ver) pair to have a
           reviewed row in bench/gate/lean-drift.tsv matching its Lean digests and item-scoped code
           digest.
        2. Every non-test Rust file under leap/ or kernel/src/ whose changes from a foreign-version
           merge parent were dropped during a cross-version merge in BASE..HEAD (or reverted before
           HEAD) to have a reviewed `dropped` row in bench/gate/lean-drift.tsv matching the digest
           of its dropped lines. For `kernel/src/`, reviewed rows may record either a version-rule
           reason or `pending #<issue-or-pr>`, and are only re-flagged when the foreign branch
           changes that file again.
      Never installs toolchains unless `--install` is passed.

Known limits (a green check does NOT prove zero drift):
  - Sees cross-version merges and toolchain bumps only. A backport cherry-picked or written as an
    ordinary commit on one branch does not trigger `check`.
  - Not transitive: if a replaced Lean function is unchanged while a helper it calls changed, the
    replaced function is not flagged (unless the helper is itself cited or in a ported file).
  - For an `override` whose `prim!` wrapper delegates to a separate helper function, the code digest
    covers the wrapper/registration block rather than every transitive Rust callee.
  - Declaration citations (`cited`) scan `///` and `//!` doc comments, not inline `//` comments.
  - Does not inspect Lean's C++ runtime or kernel sources; covers Lean/, Init/, and Std/ only.
  - Builtin options are tracked only when leap references the option name as a string literal; a
    brand-new Lean option leap never names shows up only through the Lean function that reads it.
  - The `dropped` check covers non-test Rust files under `leap/src/`, `leap/lean-rt/src/`,
    `leap/leap-sys/src/`, `leap/lean-native/src/`, and `kernel/src/` only; `leap/lean-meta/*.lean`,
    generated files (`views.rs`, `calls.rs`, `overrides.rs`), and everything outside those
    prefixes are not inspected by `dropped`.
"""
import argparse
from collections import Counter
import hashlib
import os
import re
import subprocess
import sys
from pathlib import Path

TOOLCHAIN_FILE = 'leap/lean-meta/lean-toolchain'
OVERRIDES_LIST = 'leap/lean-rt/src/overrides.list'
VIEWS_LIST = 'leap/lean-rt/src/views.list'
VIEWS_RS = 'leap/lean-rt/src/views.rs'
PORTS_TSV = 'bench/gate/lean-ports.tsv'
REVIEW_TSV = 'bench/gate/lean-drift.tsv'

DROPPED_RS_PREFIXES = (
    'leap/src/',
    'leap/lean-rt/src/',
    'leap/leap-sys/src/',
    'leap/lean-native/src/',
    'kernel/src/',
)
DROPPED_EXCLUDED_FILES = {
    VIEWS_RS,
    'leap/lean-rt/src/calls.rs',
    'leap/lean-rt/src/overrides.rs',
}

LEAN_ROOTS = ('Lean', 'Init', 'Std')
OWN_PREFIXES = ('Leap.', 'leap.')
# Match char literals (e.g. '"') before string quotes so `'"'` never flips string state.
COMMENT_TOKEN_RE = re.compile(r"'(?:\\.|[^'\\])'|\\.|\"|/-|-/|--[^\n]*")

DECL_RE = re.compile(
    r'^(?P<indent>[ \t]*)'
    r'(?:@\[[^\]]*\]\s*)*'
    r'(?:(?:private|protected|public|partial|unsafe|noncomputable|nonrec|meta|scoped|local)\s+)*'
    r'(?P<kw>class[ \t]+inductive|class[ \t]+abbrev|def|theorem|abbrev|instance|structure|inductive|class|'
    r'opaque|axiom|builtin_initialize|initialize|register_builtin_option|macro|syntax|elab|'
    r'declare_syntax_cat|(?:builtin_)?d?simproc(?:_decl)?)\s+'
    r'(?:\[[^\]]*\]\s+)?'
    r'(?P<name>[^\s:(\[{]+)',
    re.M,
)
NS_RE = re.compile(
    r'^[ \t]{0,2}'
    r'(?:@\[[^\]]*\]\s*)*'
    r'(?:(?:public|private|protected|noncomputable|meta|unsafe|partial)\s+)*'
    r'(namespace|section|mutual|end)(?:[ \t]+([^\s]+))?[ \t]*$'
)
STRUCT_KW = {'structure', 'inductive', 'class', 'class inductive'}

# Matches string-registered overrides: rt.over*("Lean...", ...), externs t(_, "Lean..."),
# and table rows ("Lean...", fn_name) inside register() functions.
OVER_CALL_RE = re.compile(r'\.over(?:_typed|_specialized)?\s*\(\s*"((?:_private\.|Lean\.|Init\.|Std\.)[^"]+)"')
EXTERN_T_RE = re.compile(r'\bt\s*\(\s*"[^"]+"\s*,\s*"((?:_private\.|Lean\.|Init\.|Std\.)[^"]+)"')
TABLE_PAIR_RE = re.compile(r'\(\s*"((?:_private\.|Lean\.|Init\.|Std\.)[^"]+)"\s*,')
ARRAY_STR_RE = re.compile(r'"((?:_private\.|Lean\.|Init\.|Std\.)[^"]+)"')
OVERRIDE_ALIAS_RE = re.compile(r'\b(?:lean_rt|crate)::overrides::([A-Za-z0-9_]+)\b')
VIEW_REF_RE = re.compile(r'\b(?:views|lean)::([A-Z][A-Za-z0-9_]*)\b')
LEAN_FILE_CITE_RE = re.compile(r'\b((?:[A-Z][A-Za-z0-9_]+/)*[A-Z][A-Za-z0-9_]+\.lean)\b')
DOC_QUAL_IDENT_RE = re.compile(r'`([A-Z][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_?!\']*)+)`')
DOC_LEANS_IDENT_RE = re.compile(r"Lean's\s+`([A-Za-z_][A-Za-z0-9_?!'.]*)`")


def git(*args, cwd=None, check=True):
    return subprocess.run(
        ['git', '-c', 'core.quotepath=false', *args],
        cwd=cwd, check=check, capture_output=True, text=True,
    ).stdout


def git_show(rev, path, cwd=None):
    r = subprocess.run(
        ['git', 'show', f'{rev}:{path}'], cwd=cwd, capture_output=True, text=True
    )
    return r.stdout if r.returncode == 0 else None


def _cat_file_batch(specs, cwd=None):
    """Fetch `(key, git_object_spec)` pairs in one `git cat-file --batch` call."""
    if not specs:
        return {}
    proc = subprocess.Popen(
        ['git', 'cat-file', '--batch'],
        cwd=cwd,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
    )
    req = ''.join(f'{spec}\n' for _, spec in specs).encode('utf-8')
    out_bytes, _ = proc.communicate(req)
    result = {}
    mv = memoryview(out_bytes)
    pos = 0
    n = len(out_bytes)
    for key, _ in specs:
        nl = out_bytes.find(b'\n', pos)
        if nl < 0:
            break
        header = out_bytes[pos:nl].decode('utf-8', errors='replace')
        pos = nl + 1
        if header.endswith(' missing'):
            continue
        size = int(header.split()[2])
        result[key] = bytes(mv[pos:pos + size]).decode('utf-8', errors='replace')
        pos += size + 1  # trailing newline after blob
        if pos > n:
            break
    return result


def git_show_many(rev, paths, cwd=None):
    """Fetch many blobs at `rev` in one `git cat-file --batch` call."""
    return _cat_file_batch([(p, f'{rev}:{p}') for p in dict.fromkeys(paths)], cwd=cwd)


def git_show_revs(revs, path, cwd=None):
    """Fetch `path` at many revisions in one `git cat-file --batch` call."""
    return _cat_file_batch([(r, f'{r}:{path}') for r in dict.fromkeys(revs)], cwd=cwd)


def git_ls_tree(rev, prefix, cwd=None):
    out = git('ls-tree', '-r', '--name-only', rev, '--', prefix, cwd=cwd)
    return [line for line in out.splitlines() if line]


def short_hash(text):
    return hashlib.sha256(text.encode('utf-8')).hexdigest()[:12]


def toolchain_version(raw):
    raw = raw.strip()
    return raw.split(':', 1)[1] if ':' in raw else raw


def elan_dir_name(tc):
    tc = tc.strip()
    if ':' not in tc:
        tc = f'leanprover/lean4:{tc}'
    return tc.replace('/', '--').replace(':', '---')


def resolve_lean_src(ver_or_tc, explicit=None, src_root=None, allow_install=False):
    if explicit:
        p = Path(explicit)
        if not p.is_dir():
            raise SystemExit(f'lean-drift: source directory not found: {p}')
        return p
    elan_name = elan_dir_name(ver_or_tc)
    roots = []
    if src_root:
        roots.append(Path(src_root))
    elan_home = Path(os.environ.get('ELAN_HOME', Path.home() / '.elan'))
    roots.append(elan_home / 'toolchains')
    for root in roots:
        for candidate in (
            root / elan_name / 'src' / 'lean',
            root / toolchain_version(ver_or_tc) / 'src' / 'lean',
            root / toolchain_version(ver_or_tc),
        ):
            if candidate.is_dir() and any((candidate / r).is_dir() for r in LEAN_ROOTS):
                return candidate
    if allow_install:
        tc = ver_or_tc.strip()
        if ':' not in tc:
            tc = f'leanprover/lean4:{tc}'
        try:
            subprocess.run(['elan', 'toolchain', 'install', '--no-self-update', tc], check=True)
        except FileNotFoundError:
            raise SystemExit(f'lean-drift: missing Lean source for {ver_or_tc} and `elan` is not installed')
        candidate = elan_home / 'toolchains' / elan_name / 'src' / 'lean'
        if candidate.is_dir():
            return candidate
    raise SystemExit(
        f'lean-drift: missing Lean source for {ver_or_tc} under {elan_home / "toolchains"} '
        f'(install with `elan toolchain install {ver_or_tc}` or pass --src-root)'
    )


def strip_lean_comments(text):
    """Strip nested /- ... -/ block comments and -- line comments, preserving line count."""
    if '/-' not in text and '--' not in text:
        return text
    out = []
    pos = 0
    depth = 0
    in_str = False
    for m in COMMENT_TOKEN_RE.finditer(text):
        start, end = m.span()
        tok = m.group(0)
        if depth > 0:
            if start > pos:
                seg = text[pos:start]
                nl = seg.count('\n')
                if nl:
                    out.append('\n' * nl)
                out.append(' ')
            if tok == '/-':
                depth += 1
            elif tok == '-/':
                depth -= 1
            elif '\n' in tok:
                out.append('\n' * tok.count('\n'))
        elif in_str:
            out.append(text[pos:end])
            if tok == '"':
                in_str = False
        else:
            if start > pos:
                out.append(text[pos:start])
            if tok == '"':
                in_str = True
                out.append(tok)
            elif tok == '/-':
                depth = 1
                out.append('  ')
            elif tok.startswith('--'):
                out.append(' ')
            else:
                out.append(tok)
        pos = end
    if pos < len(text):
        if depth == 0:
            out.append(text[pos:])
        else:
            out.append('\n' * text[pos:].count('\n'))
    return ''.join(out)


def parse_lean_file(path, rel):
    """Return dict of full_name -> list of (kw, normalized_body, rel)."""
    try:
        raw = path.read_text(encoding='utf-8')
    except OSError:
        return {}
    clean = strip_lean_comments(raw)
    lines = clean.splitlines(keepends=True)

    offsets = []
    pos = 0
    for line in lines:
        offsets.append(pos)
        pos += len(line)

    ns_events = []
    stack = []  # ('ns', [parts]) | ('sec', [parts]) | ('mutual', [])
    for idx, line in enumerate(lines):
        m = NS_RE.match(line.rstrip('\r\n'))
        if not m:
            continue
        kw, arg = m.group(1), m.group(2)
        if kw == 'namespace' and arg:
            stack.append(('ns', arg.split('.')))
        elif kw == 'section':
            stack.append(('sec', arg.split('.') if arg else []))
        elif kw == 'mutual':
            stack.append(('mutual', []))
        elif kw == 'end':
            if not arg:
                if stack:
                    stack.pop()
            else:
                parts = arg.split('.')
                while stack and parts:
                    kind, top = stack[-1]
                    if not top:
                        stack.pop()
                        continue
                    if top == parts[-len(top):]:
                        parts = parts[:-len(top)]
                        stack.pop()
                    elif len(top) > len(parts) and top[-len(parts):] == parts:
                        stack[-1] = (kind, top[:-len(parts)])
                        parts = []
                    else:
                        stack.pop()
                        break
        ns_events.append((offsets[idx], tuple(p for k, ps in stack if k == 'ns' for p in ps)))

    def ns_at(offset):
        cur = ()
        for ev_pos, ns in ns_events:
            if ev_pos > offset:
                break
            cur = ns
        return cur

    matches = list(DECL_RE.finditer(clean))
    decls = {}
    for i, m in enumerate(matches):
        if len(m.group('indent')) > 2:
            continue
        end = matches[i + 1].start() if i + 1 < len(matches) else len(clean)
        body = re.sub(r'\s+', ' ', clean[m.start():end]).strip()
        kw = re.sub(r'\s+', ' ', m.group('kw'))
        raw_name = m.group('name').strip('«»')
        if raw_name.startswith('_root_.'):
            full = raw_name[len('_root_.'):]
        else:
            ns = ns_at(m.start())
            full = '.'.join((*ns, raw_name)) if ns else raw_name
        decls.setdefault(full, []).append((kw, body, rel))
    return decls


def load_lean_tree(src_dir):
    """Index all declarations across Lean/, Init/, Std/."""
    by_full = {}     # full_name -> list of (kw, body, rel)
    by_file = {}     # rel -> dict[full_name, list[(kw, body, rel)]]
    by_short = {}    # short_name -> set[full_name]
    options = {}     # option_name -> (body, rel)
    for root in LEAN_ROOTS:
        root_dir = src_dir / root
        if not root_dir.is_dir():
            continue
        for dp, _, fs in os.walk(root_dir):
            for f in sorted(fs):
                if not f.endswith('.lean'):
                    continue
                p = Path(dp) / f
                rel = p.relative_to(src_dir).as_posix()
                file_decls = parse_lean_file(p, rel)
                by_file[rel] = file_decls
                for full, entries in file_decls.items():
                    by_full.setdefault(full, []).extend(entries)
                    by_short.setdefault(full.rsplit('.', 1)[-1], set()).add(full)
                    for kw, body, _ in entries:
                        if kw == 'register_builtin_option':
                            opt_m = re.search(r'register_builtin_option\s+([^\s:]+)', body)
                            if opt_m:
                                options[opt_m.group(1)] = (body, rel)
    return by_full, by_file, by_short, options


def normalize_override_name(name):
    """Map an IR override symbol name to (target_rel_or_None, base_lean_name)."""
    target_rel = None
    s = name
    s = re.sub(r'\._at_\..*$', '', s)
    for suf in ('._redArg', '._boxed', '._impl', '._closed_0', '._cstage1', '._cstage2'):
        if s.endswith(suf):
            s = s[:-len(suf)]
    m = re.match(r'^_private\.(.+?)\.\d+\.(.+)$', s)
    if m:
        mod_path, decl = m.group(1), m.group(2)
        target_rel = mod_path.replace('.', '/') + '.lean'
        s = decl
    return target_rel, s


def parse_views_rs_blocks(text):
    """Split generated leap/lean-rt/src/views.rs into {lean_type: impl Shape layout block}."""
    if not text:
        return {}
    header_re = re.compile(r'^/// `([^`]+)`\n(?:pub (?:enum|struct|type) )', re.M)
    matches = list(header_re.finditer(text))
    blocks = {}
    for i, m in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else len(text)
        section = text[m.start():end]
        # Hash the `impl Shape` layout (tags, field counts, scalar sizes, field types) rather than
        # helper method codegen so Rust-only Views.lean refactors don't churn unrelated views.
        sm = re.search(r'impl(?:<[^>]*>)?\s+Shape\s+for\s+[^{]+\{', section)
        if sm:
            blocks[m.group(1)] = extract_braced_block(section, sm.start())
        else:
            blocks[m.group(1)] = section
    return blocks


def extract_braced_block(src, start):
    """Return `src[start..=matching_close_brace]` starting from the first `{` at or after `start`."""
    brace = src.find('{', start)
    if brace < 0:
        return src[start:].splitlines()[0]
    depth = 0
    i = brace
    n = len(src)
    in_str = False
    while i < n:
        ch = src[i]
        if in_str:
            if ch == '\\' and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
            elif ch == '{':
                depth += 1
            elif ch == '}':
                depth -= 1
                if depth == 0:
                    return src[start:i + 1].strip()
        i += 1
    return src[start:].strip()


def extract_following_item(src, line_offsets, idx):
    """Return the Rust item body following a doc comment at line `idx` (or empty string)."""
    lines = src.splitlines()
    for k in range(idx + 1, min(idx + 16, len(lines))):
        nxt = lines[k].strip()
        if not nxt or nxt.startswith(('///', '//!', '#[')):
            continue
        return extract_braced_block(src, line_offsets[k])
    return ''


def line_start_offsets(src):
    offsets = []
    pos = 0
    for line in src.splitlines(keepends=True):
        offsets.append(pos)
        pos += len(line)
    return offsets
def strip_cfg_test_mods(src):
    """Remove inline `#[cfg(test)] mod <name> { ... }` blocks without dropping non-test items."""
    out = []
    pos = 0
    for m in re.finditer(r'^[ \t]*#\[cfg\(test\)\][ \t]*\n[ \t]*(?:pub\s+)?mod\s+[A-Za-z0-9_]+\s*\{', src, re.M):
        if m.start() < pos:
            continue
        out.append(src[pos:m.start()])
        block = extract_braced_block(src, m.start())
        end = src.find(block, m.start()) + len(block)
        pos = end
    out.append(src[pos:])
    return ''.join(out)


def extract_enclosing_block(src, match_pos):
    """Extract the enclosing `prim! { ... }` or `fn ... { ... }` block (or line) around `match_pos`."""
    line_start = src.rfind('\n', 0, match_pos) + 1
    line_end = src.find('\n', match_pos)
    if line_end < 0:
        line_end = len(src)
    # Look back up to 6 lines for `prim! {` or `fn ` header.
    search_start = line_start
    for _ in range(6):
        prev = src.rfind('\n', 0, max(0, search_start - 1))
        search_start = prev + 1 if prev >= 0 else 0
    window = src[search_start:line_end]
    hdr = None
    for m in re.finditer(r'(?:lean_rt::)?prim!\s*\{|(?:pub(?:\([^)]*\))?\s+)?(?:unsafe\s+)?fn\s+[A-Za-z0-9_]+', window):
        hdr = search_start + m.start()
    if hdr is None:
        return src[line_start:line_end].strip()
    brace = src.find('{', hdr)
    if brace < 0 or brace > match_pos + 400:
        return src[line_start:line_end].strip()
    depth = 0
    i = brace
    n = len(src)
    in_str = False
    while i < n:
        ch = src[i]
        if in_str:
            if ch == '\\' and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
            elif ch == '{':
                depth += 1
            elif ch == '}':
                depth -= 1
                if depth == 0:
                    return src[hdr:i + 1].strip()
        i += 1
    return src[line_start:line_end].strip()


def extract_leap_items(rev, cwd=None):
    """Extract overrides, views, ports, cited declarations, and Rust sources at git revision `rev`."""
    rust_src_files = [p for p in git_ls_tree(rev, 'leap/src', cwd=cwd) if p.endswith('.rs')]
    rt_files = [
        p for p in git_ls_tree(rev, 'leap/lean-rt/src', cwd=cwd)
        if p.endswith('.rs') and p not in (VIEWS_RS, 'leap/lean-rt/src/calls.rs', 'leap/lean-rt/src/overrides.rs')
    ]
    meta_paths = [OVERRIDES_LIST, VIEWS_LIST, VIEWS_RS, PORTS_TSV]
    blobs = git_show_many(rev, meta_paths + rust_src_files + rt_files, cwd=cwd)

    # 1. overrides.list + string/table registrations + per-item Rust snippets
    overrides = {}  # lean_symbol -> (set[rust_path], list[snippet])
    ov_text = blobs.get(OVERRIDES_LIST, '')
    alias_to_sym = {}
    for line in ov_text.splitlines():
        line = line.split('#', 1)[0].strip()
        if not line:
            continue
        sym = line.split()[0]
        if sym.startswith(OWN_PREFIXES):
            continue
        overrides.setdefault(sym, (set(), []))
        overrides[sym][0].add(OVERRIDES_LIST)
        overrides[sym][1].append(f'list:{line}')
        if ' as ' in line:
            _, alias = [x.strip() for x in line.split(' as ', 1)]
            alias_to_sym[alias] = sym
        else:
            alias = ''.join(part[:1].upper() + part[1:] for part in re.split(r'[._]+', sym) if part)
            alias_to_sym[alias] = sym

    scan_files = [
        p for p in rust_src_files + rt_files
        if p.startswith(('leap/src/elab/lean_meta/', 'leap/lean-rt/src/prims/'))
    ]
    for rel in scan_files:
        src = strip_cfg_test_mods(blobs.get(rel, ''))
        for m in OVERRIDE_ALIAS_RE.finditer(src):
            sym = alias_to_sym.get(m.group(1))
            if sym and sym in overrides:
                overrides[sym][0].add(rel)
                overrides[sym][1].append(f'{rel}:{extract_enclosing_block(src, m.start())}')
        for m in OVER_CALL_RE.finditer(src):
            sym = m.group(1)
            overrides.setdefault(sym, (set(), []))
            overrides[sym][0].add(rel)
            overrides[sym][1].append(f'{rel}:{extract_enclosing_block(src, m.start())}')
        if rel.endswith('/externs.rs'):
            for m in EXTERN_T_RE.finditer(src):
                sym = m.group(1)
                overrides.setdefault(sym, (set(), []))
                overrides[sym][0].add(rel)
                ls = src.rfind('\n', 0, m.start()) + 1
                le = src.find('\n', m.end())
                overrides[sym][1].append(f'{rel}:{src[ls:(le if le >= 0 else len(src))].strip()}')
        if rel.endswith(('/env.rs', '/boundary.rs', '/env/compiler.rs')):
            reg_m = re.search(r'\bfn register\b', src)
            if reg_m:
                tail = src[reg_m.start():]
                for m in TABLE_PAIR_RE.finditer(tail):
                    sym = m.group(1)
                    overrides.setdefault(sym, (set(), []))
                    overrides[sym][0].add(rel)
                    ls = tail.rfind('\n', 0, m.start()) + 1
                    le = tail.find('\n', m.end())
                    overrides[sym][1].append(f'{rel}:{tail[ls:(le if le >= 0 else len(tail))].strip()}')
                for m in re.finditer(r'for\s+n\s+in\s+\[([^\]]+)\]', tail):
                    for sm in ARRAY_STR_RE.finditer(m.group(1)):
                        sym = sm.group(1)
                        overrides.setdefault(sym, (set(), []))
                        overrides[sym][0].add(rel)
                        overrides[sym][1].append(f'{rel}:{m.group(0).strip()}')

    # 2. views.list + generated views.rs block + exact referencing lines
    views = {}  # lean_type -> (set[rust_path], list[snippet])
    view_alias = {}
    vw_text = blobs.get(VIEWS_LIST, '')
    views_blocks = parse_views_rs_blocks(blobs.get(VIEWS_RS, ''))
    for line in vw_text.splitlines():
        line = line.split('#', 1)[0].strip()
        if not line:
            continue
        tokens = line.split()
        ty = tokens[0]
        if ty.startswith(OWN_PREFIXES):
            continue
        views.setdefault(ty, (set(), []))
        views[ty][0].add(VIEWS_LIST)
        views[ty][1].append(f'list:{line}')
        if ty in views_blocks:
            views[ty][1].append(f'views.rs:{views_blocks[ty]}')
        if 'as' in tokens:
            idx = tokens.index('as')
            rust_name = tokens[idx + 1] if idx + 1 < len(tokens) else ty.rsplit('.', 1)[-1]
        else:
            rust_name = ty.rsplit('.', 1)[-1]
        view_alias[rust_name] = ty

    src_blobs = {p: strip_cfg_test_mods(blobs.get(p, '')) for p in rust_src_files}
    rt_blobs = {p: strip_cfg_test_mods(blobs.get(p, '')) for p in rt_files}
    for p, blob in list(src_blobs.items()) + list(rt_blobs.items()):
        for line in blob.splitlines():
            if '::' not in line:
                continue
            for m in VIEW_REF_RE.finditer(line):
                ty = view_alias.get(m.group(1))
                if ty and ty in views:
                    views[ty][0].add(p)
                    views[ty][1].append(f'{p}:{line.strip()}')

    # 3. Manual additions in lean-ports.tsv + automatic `.lean` file and doc-comment citations
    manual_ports = {}  # lean_file -> set[rust_path]
    pt_text = blobs.get(PORTS_TSV, '')
    for line in pt_text.splitlines():
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        lean_file, rust_paths = line.split('\t', 1)
        manual_ports[lean_file] = {p.strip() for p in rust_paths.split(',') if p.strip()}

    cited_file_tokens = {}  # token -> (set[rust_path], list[snippet])
    cited_decl_tokens = {}  # (ident, is_leans_bare) -> (set[rust_path], list[snippet])
    for p, blob in src_blobs.items():
        lines = blob.splitlines()
        offsets = line_start_offsets(blob)
        for idx, line in enumerate(lines):
            s = line.lstrip()
            if not s.startswith('//'):
                continue
            file_hits = list(LEAN_FILE_CITE_RE.finditer(s))
            if file_hits:
                if s.startswith('///'):
                    body = extract_following_item(blob, offsets, idx)
                    fsnip = f'{p}:{s.strip()}\n{body}'
                elif s.startswith('//!'):
                    fsnip = f'{p}:{s.strip()}'
                else:
                    fsnip = f'{p}:{extract_enclosing_block(blob, offsets[idx])}'
                for m in file_hits:
                    cited_file_tokens.setdefault(m.group(1), (set(), []))
                    cited_file_tokens[m.group(1)][0].add(p)
                    cited_file_tokens[m.group(1)][1].append(fsnip)
            if s.startswith(('///', '//!')):
                body = extract_following_item(blob, offsets, idx) if s.startswith('///') else ''
                snip = f'{p}:{s.strip()}\n{body}' if body else f'{p}:{s.strip()}'
                for m in DOC_QUAL_IDENT_RE.finditer(s):
                    tok = m.group(1)
                    if tok.startswith(OWN_PREFIXES):
                        continue
                    cited_decl_tokens.setdefault((tok, False), (set(), []))
                    cited_decl_tokens[(tok, False)][0].add(p)
                    cited_decl_tokens[(tok, False)][1].append(snip)
                for m in DOC_LEANS_IDENT_RE.finditer(s):
                    tok = m.group(1)
                    if tok.startswith(OWN_PREFIXES) or '.' in tok:
                        continue
                    cited_decl_tokens.setdefault((tok, True), (set(), []))
                    cited_decl_tokens[(tok, True)][0].add(p)
                    cited_decl_tokens[(tok, True)][1].append(snip)

    return overrides, views, manual_ports, cited_file_tokens, cited_decl_tokens, src_blobs


def decl_digest(entries):
    if not entries:
        return '-'
    norm = '\n'.join(f'{kw}:{rel}:{body}' for kw, body, rel in sorted(entries))
    return short_hash(norm)


def snippet_digest(snippets):
    if not snippets:
        return '-'
    norm = '\n'.join(sorted(set(snippets)))
    return short_hash(norm)


def resolve_decl(name, by_full, by_file, target_rel=None):
    """Find declaration entries matching `name` (optionally scoped to `target_rel`)."""
    def non_type_entries(entries):
        return [e for e in entries if e[0] not in STRUCT_KW]

    if target_rel and target_rel in by_file:
        fmap = by_file[target_rel]
        if name in fmap:
            return fmap[name]
        matches = []
        for full, entries in fmap.items():
            if full == name or name.endswith('.' + full) or full.endswith('.' + name):
                matches.extend(entries)
        if matches:
            return matches
        if '.' in name:
            parent = name.rsplit('.', 1)[0]
            if parent in fmap:
                pe = non_type_entries(fmap[parent])
                if pe:
                    return pe
    if name in by_full:
        return by_full[name]
    if '.' in name:
        parent = name.rsplit('.', 1)[0]
        if parent in by_full:
            pe = non_type_entries(by_full[parent])
            if pe:
                return pe
    return []


def resolve_cited_file(token, all_files):
    """Resolve a `.lean` citation like `Elab/App.lean` or `CoreM.lean` to a unique Lean file."""
    if token in all_files:
        return token
    suffix = '/' + token
    matches = [f for f in all_files if f.endswith(suffix)]
    if len(matches) == 1:
        return matches[0]
    return None


def build_suffix_index(all_full_names):
    """Index every dot-suffix of full Lean names to the set of full names having that suffix."""
    idx = {}
    for full in all_full_names:
        parts = full.split('.')
        for i in range(1, len(parts)):
            suf = '.'.join(parts[i:])
            idx.setdefault(suf, set()).add(full)
    return idx


def compute_drift(ver_a, ver_b, src_a, src_b, rev='HEAD', cwd=None):
    """Return sorted list of drifting/unresolved items:
    (kind, name, lean_file, change, digest_a, digest_b, code_hash, rust_paths).
    """
    full_a, file_a, short_a, opts_a = load_lean_tree(src_a)
    full_b, file_b, short_b, opts_b = load_lean_tree(src_b)
    overrides, views, manual_ports, cited_file_tokens, cited_decl_tokens, src_blobs = extract_leap_items(rev, cwd=cwd)

    items = []
    covered_full_names = set()

    # 1. Replaced functions (overrides)
    for sym, (rpaths, snippets) in sorted(overrides.items()):
        trel, base = normalize_override_name(sym)
        ea = resolve_decl(base, full_a, file_a, trel)
        eb = resolve_decl(base, full_b, file_b, trel)
        da, db = decl_digest(ea), decl_digest(eb)
        if da == '-' and db == '-':
            chash = snippet_digest(snippets)
            items.append(('unresolved', f'override:{sym}', trel or '-', 'unresolved', '-', '-', chash, sorted(rpaths)))
            continue
        covered_full_names.add(base)
        if da != db:
            lfile = (eb or ea)[0][2] if (eb or ea) else (trel or '-')
            chg = 'new' if da == '-' else 'gone' if db == '-' else 'changed'
            chash = snippet_digest(snippets)
            items.append(('override', sym, lfile, chg, da, db, chash, sorted(rpaths)))

    # 2. Data-structure views (views.list)
    for ty, (rpaths, snippets) in sorted(views.items()):
        trel, base = normalize_override_name(ty)
        ea = [e for e in resolve_decl(base, full_a, file_a, trel) if e[0] in STRUCT_KW]
        eb = [e for e in resolve_decl(base, full_b, file_b, trel) if e[0] in STRUCT_KW]
        if not ea and not eb:
            ea = resolve_decl(base, full_a, file_a, trel)
            eb = resolve_decl(base, full_b, file_b, trel)
        da, db = decl_digest(ea), decl_digest(eb)
        if da == '-' and db == '-':
            chash = snippet_digest(snippets)
            items.append(('unresolved', f'view:{ty}', trel or '-', 'unresolved', '-', '-', chash, sorted(rpaths)))
            continue
        covered_full_names.add(base)
        if da != db:
            lfile = (eb or ea)[0][2] if (eb or ea) else (trel or '-')
            chg = 'new' if da == '-' else 'gone' if db == '-' else 'changed'
            chash = snippet_digest(snippets)
            items.append(('view', ty, lfile, chg, da, db, chash, sorted(rpaths)))

    # 3. Native ports: manual lean-ports.tsv + auto-discovered `.lean` citations in leap/src comments.
    all_lean_files = sorted(set(file_a) | set(file_b))
    ports = {}  # lean_file -> (set[rust_path], list[snippet], is_manual_only)
    # Manual ports can also live in the runtime and system crates. Include those
    # files in the port hash without scanning them for elaborator citations.
    extra = {p for paths in manual_ports.values() for p in paths if p.endswith('.rs') and p not in src_blobs}
    port_blobs = src_blobs | {p: strip_cfg_test_mods(blob) for p, blob in git_show_many(rev, extra, cwd=cwd).items()}
    for lf, rps in manual_ports.items():
        ports[lf] = (set(rps), [], True)
    for token, (rpaths, snippets) in cited_file_tokens.items():
        resolved = resolve_cited_file(token, all_lean_files)
        if resolved:
            if resolved in ports:
                ports[resolved][0].update(rpaths)
                ports[resolved][1].extend(snippets)
                ports[resolved] = (ports[resolved][0], ports[resolved][1], False)
            else:
                ports[resolved] = (set(rpaths), list(snippets), False)
    for lfile, (rpaths, snippets, manual_only) in sorted(ports.items()):
        fa = file_a.get(lfile, {})
        fb = file_b.get(lfile, {})
        all_names = sorted(set(fa) | set(fb))
        changed_a = []
        changed_b = []
        for n in all_names:
            ea = fa.get(n, [])
            eb = fb.get(n, [])
            if decl_digest(ea) != decl_digest(eb):
                changed_a.extend(ea)
                changed_b.extend(eb)
        if changed_a or changed_b:
            da, db = decl_digest(changed_a), decl_digest(changed_b)
            chg = 'new' if da == '-' else 'gone' if db == '-' else 'changed'
            if snippets:
                runtime = [f'{rp}:{port_blobs[rp]}' for rp in rpaths if rp in extra and rp in port_blobs]
                chash = snippet_digest(snippets + runtime)
            elif manual_only:
                # Manual-only rows have no cited function block; hash their declared Rust files.
                m_snips = []
                for rp in sorted(rpaths):
                    if rp in port_blobs:
                        m_snips.append(f'{rp}:{port_blobs[rp]}')
                    else:
                        for sp, sblob in sorted(src_blobs.items()):
                            if sp.startswith(rp.rstrip('/') + '/'):
                                m_snips.append(f'{sp}:{sblob}')
                chash = snippet_digest(m_snips)
            else:
                chash = '-'
            items.append(('port', lfile, lfile, chg, da, db, chash, sorted(rpaths)))

    # 4. Lean declarations cited in leap/src doc comments (`///` / `//!`), resolving uniquely and not already covered.
    all_full = set(full_a) | set(full_b)
    suffix_idx = build_suffix_index(all_full)
    cited_resolved = {}  # full_name -> (set[rust_path], list[snippet])
    for (tok, is_bare), (rpaths, snippets) in cited_decl_tokens.items():
        target = None
        if tok in all_full:
            target = tok
        elif not is_bare:
            cands = suffix_idx.get(tok)
            if cands and len(cands) == 1:
                target = next(iter(cands))
        else:
            cands = (short_a.get(tok, set()) | short_b.get(tok, set()))
            # Restrict bare `Lean's \`foo\`` lookups to declarations under `Lean/`.
            lean_cands = {c for c in cands if c.startswith('Lean.')}
            if len(lean_cands) == 1:
                target = next(iter(lean_cands))
        if not target or target in covered_full_names:
            continue
        cited_resolved.setdefault(target, (set(), []))
        cited_resolved[target][0].update(rpaths)
        cited_resolved[target][1].extend(snippets)

    for full, (rpaths, snippets) in sorted(cited_resolved.items()):
        ea = full_a.get(full, [])
        eb = full_b.get(full, [])
        da, db = decl_digest(ea), decl_digest(eb)
        if da != db:
            lfile = (eb or ea)[0][2]
            chg = 'new' if da == '-' else 'gone' if db == '-' else 'changed'
            chash = snippet_digest(snippets)
            items.append(('cited', full, lfile, chg, da, db, chash, sorted(rpaths)))

    # 5. Builtin options referenced as string literals in leap/src
    all_opts = sorted(set(opts_a) | set(opts_b))
    for opt in all_opts:
        ba = opts_a.get(opt)
        bb = opts_b.get(opt)
        da = short_hash(ba[0]) if ba else '-'
        db = short_hash(bb[0]) if bb else '-'
        if da == db:
            continue
        needle = f'"{opt}"'
        users = []
        snippets = []
        for p, blob in sorted(src_blobs.items()):
            if needle not in blob:
                continue
            users.append(p)
            for line in blob.splitlines():
                if needle in line:
                    snippets.append(f'{p}:{line.strip()}')
        if not users:
            continue
        lfile = (bb or ba)[1]
        chg = 'new' if da == '-' else 'gone' if db == '-' else 'changed'
        chash = snippet_digest(snippets)
        items.append(('option', opt, lfile, chg, da, db, chash, users))

    return items


def load_review_tsv(rev, cwd=None):
    """Parse bench/gate/lean-drift.tsv at `rev` into dict keyed by (from_ver, to_ver, kind, name)."""
    text = git_show(rev, REVIEW_TSV, cwd=cwd)
    out = {}
    if not text:
        return out
    for lineno, line in enumerate(text.splitlines(), 1):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        cols = line.split('\t')
        if len(cols) < 8:
            raise SystemExit(f'lean-drift: {REVIEW_TSV}:{lineno}: expected 8 tab-separated columns')
        from_v, to_v, kind, name, da, db, chash, resolution = cols[:8]
        out[(from_v, to_v, kind, name)] = (da, db, chash, resolution)
    return out


def is_dropped_tracked_rs(path):
    return (
        path.endswith('.rs')
        and path.startswith(DROPPED_RS_PREFIXES)
        and path not in DROPPED_EXCLUDED_FILES
        and not path.endswith('_tests.rs')
        and '/tests/' not in path
    )


def norm_rust_code_line(line):
    """Normalize a Rust source line, returning None for comments, conflict markers, and punctuation-only lines."""
    s = line.strip()
    if (
        not s
        or s.startswith(('//', '/*', '*/', '* ', '<<<<<<<', '=======', '>>>>>>>', '|||||||'))
        or s == '*'
        or not any(ch.isalnum() for ch in s)
    ):
        return None
    return s


def rust_code_line_counts(text):
    if not text:
        return Counter()
    stripped = strip_cfg_test_mods(text)
    return Counter(n for line in stripped.splitlines() if (n := norm_rust_code_line(line)))


def split_diff_by_file(diff_text):
    """Parse a multi-file `-U0` unified diff into `{new_path: (old_path, list[(del_lines, add_lines)])}`."""
    by_file = {}
    old_path = None
    new_path = None
    cur_del = []
    cur_add = []
    in_hunk = False

    def flush():
        nonlocal cur_del, cur_add
        if new_path and in_hunk and (cur_del or cur_add):
            entry = by_file.setdefault(new_path, (old_path or new_path, []))
            entry[1].append((cur_del, cur_add))
        cur_del = []
        cur_add = []

    for line in diff_text.splitlines():
        if line.startswith('diff --git '):
            flush()
            in_hunk = False
            rest = line[len('diff --git '):]
            parts = rest.split(' b/', 1)
            if len(parts) == 2 and parts[0].startswith('a/'):
                old_path = parts[0][2:]
                new_path = parts[1]
            else:
                old_path = None
                new_path = None
        elif line.startswith('--- a/'):
            old_path = line[6:]
        elif line.startswith('+++ b/'):
            new_path = line[6:]
        elif line.startswith('@@ '):
            flush()
            in_hunk = True
        elif in_hunk:
            if line.startswith('-') and not line.startswith('---'):
                n = norm_rust_code_line(line[1:])
                if n:
                    cur_del.append(n)
            elif line.startswith('+') and not line.startswith('+++'):
                n = norm_rust_code_line(line[1:])
                if n:
                    cur_add.append(n)
    flush()
    return by_file


def cross_version_merges(base, head, cwd=None):
    """Return `(target_ver, pairs, merges)` for BASE..HEAD.

    `merges` is a list of `(merge_sha, target_parent, foreign_parent, foreign_ver)` in
    reverse-chronological order (newest first) for two-parent merges targeting `target_ver` that
    bring in a foreign-version parent. Fails if a cross-version merge has more than two parents.
    """
    raw_merges = git('rev-list', '--merges', '--parents', f'{base}..{head}', cwd=cwd)
    merge_rows = [line.split() for line in raw_merges.splitlines() if line.strip()]
    revs = [head, base] + [r for parts in merge_rows for r in parts]
    raw_tcs = git_show_revs(revs, TOOLCHAIN_FILE, cwd=cwd)
    target_raw = raw_tcs.get(head)
    if not target_raw:
        return None, [], []
    target = toolchain_version(target_raw)
    others = set()
    base_raw = raw_tcs.get(base)
    if base_raw:
        bv = toolchain_version(base_raw)
        if bv != target:
            others.add(bv)

    xver_merges = []
    for parts in merge_rows:
        m, parents = parts[0], parts[1:]
        m_raw = raw_tcs.get(m)
        if not m_raw or toolchain_version(m_raw) != target:
            continue
        p_targets = []
        p_foreigns = []
        for parent in parents:
            p_raw = raw_tcs.get(parent)
            if not p_raw:
                continue
            pv = toolchain_version(p_raw)
            if pv == target:
                p_targets.append(parent)
            else:
                others.add(pv)
                p_foreigns.append((parent, pv))
        if p_targets and p_foreigns:
            if len(parents) != 2:
                raise SystemExit(
                    f'lean-drift: unsupported octopus cross-version merge {m} ({len(parents)} parents)'
                )
            p2, fv = p_foreigns[0]
            xver_merges.append((m, p_targets[0], p2, fv))
    return target, [(o, target) for o in sorted(others)], xver_merges


def compute_dropped(base, head, cwd=None, target=None, merges=None):
    """Find non-test Rust files under leap/ or kernel/src/ where a cross-version merge in BASE..HEAD
    dropped changes from a foreign-version parent (either during conflict resolution / `-s ours` or
    in a follow-up commit before HEAD).

    Returns sorted list of `(from_v, to_v, path, summary, digest, sample_lines)`.
    """
    if target is None or merges is None:
        target, _, merges = cross_version_merges(base, head, cwd=cwd)
    if not target or not merges:
        return []

    # Collect all foreign parents per foreign version so a line added by an earlier merge in
    # BASE..HEAD and later removed by a descendant foreign parent in the same range is not flagged.
    foreign_by_ver = {}  # foreign_ver -> list[rev]
    for _m, _p1, p2, fv in merges:
        lst = foreign_by_ver.setdefault(fv, [])
        if p2 not in lst:
            lst.append(p2)

    def newest_descendant(p2, fv):
        for cand in foreign_by_ver.get(fv, ()):
            if cand == p2:
                return p2
            r = subprocess.run(
                ['git', 'merge-base', '--is-ancestor', p2, cand], cwd=cwd, capture_output=True
            )
            if r.returncode == 0:
                return cand
        return p2

    # (from_v, to_v, path) -> {'absent': bool, 'entries': list[str], 'samples': list[str]}
    agg = {}

    for m, p1, p2, from_v in merges:
        rm_by_file = split_diff_by_file(git('show', '--remerge-diff', '-U0', '--format=', m, cwd=cwd))
        post_by_file = split_diff_by_file(git('diff', '-U0', m, head, cwd=cwd))
        touched = set(rm_by_file) | set(post_by_file)

        mb_res = subprocess.run(
            ['git', 'merge-base', p1, p2], cwd=cwd, capture_output=True, text=True
        )
        if mb_res.returncode != 0 or not mb_res.stdout.strip():
            continue
        mb = mb_res.stdout.strip()
        main_by_file = split_diff_by_file(git('diff', '-U0', mb, p2, cwd=cwd))
        cand_files = [
            f for f, (old_f, _) in main_by_file.items()
            if is_dropped_tracked_rs(f) and (f in touched or old_f in touched)
        ]
        if not cand_files:
            continue

        old_paths = [main_by_file[f][0] for f in cand_files]
        b_blobs = git_show_many(mb, old_paths, cwd=cwd)
        p1_blobs = git_show_many(p1, list(set(cand_files) | set(old_paths)), cwd=cwd)
        p2_blobs = git_show_many(p2, cand_files, cwd=cwd)
        h_blobs = git_show_many(head, cand_files, cwd=cwd)
        lat_rev = newest_descendant(p2, from_v)
        lat_blobs = p2_blobs if lat_rev == p2 else git_show_many(lat_rev, cand_files, cwd=cwd)

        for f in cand_files:
            old_f, hunks = main_by_file[f]
            if f not in h_blobs:
                if lat_rev != p2 and f not in lat_blobs:
                    continue
                lat_c = rust_code_line_counts(lat_blobs.get(f))
                b_c = rust_code_line_counts(b_blobs.get(old_f))
                added = [l for _, adds in hunks for l in adds if lat_c[l] > b_c[l]]
                if added:
                    rec = agg.setdefault((from_v, target, f), {'absent': True, 'entries': [], 'samples': []})
                    rec['absent'] = True
                    for l in added:
                        rec['entries'].append(f'absent:{l}')
                        rec['samples'].append(f'- {l}')
                continue

            b_c = rust_code_line_counts(b_blobs.get(old_f))
            p1_c = rust_code_line_counts(p1_blobs.get(f, p1_blobs.get(old_f)))
            p2_c = rust_code_line_counts(p2_blobs.get(f))
            h_c = rust_code_line_counts(h_blobs.get(f))
            lat_c = p2_c if lat_rev == p2 else rust_code_line_counts(lat_blobs.get(f))

            removed_by_merge = set()
            added_by_merge = set()
            for d, a in (rm_by_file.get(f, (None, []))[1] + post_by_file.get(f, (None, []))[1]):
                removed_by_merge.update(d)
                added_by_merge.update(a)

            dropped_adds = []
            dropped_dels = []
            for dels, adds in hunks:
                if adds:
                    for l in adds:
                        if (
                            l in removed_by_merge
                            and p2_c[l] > b_c[l]
                            and h_c[l] < p1_c[l] + (p2_c[l] - b_c[l])
                            and h_c[l] < p2_c[l]
                            and h_c[l] < lat_c[l]
                        ):
                            dropped_adds.append(l)
                elif dels:
                    kept = [
                        l for l in dels
                        if b_c[l] > p2_c[l]
                        and h_c[l] > p2_c[l]
                        and h_c[l] > lat_c[l]
                        and h_c[l] > p1_c[l] - (b_c[l] - p2_c[l])
                        and (l in added_by_merge or f in rm_by_file)
                    ]
                    if kept:
                        dropped_dels.extend(kept)

            if dropped_adds or dropped_dels:
                rec = agg.setdefault((from_v, target, f), {'absent': False, 'entries': [], 'samples': []})
                for l in dropped_adds:
                    rec['entries'].append(f'-:{l}')
                    rec['samples'].append(f'- {l}')
                for l in dropped_dels:
                    rec['entries'].append(f'+:{l}')
                    rec['samples'].append(f'+ {l}')

    out = []
    for (from_v, to_v, path), rec in sorted(agg.items()):
        uniq_entries = sorted(set(rec['entries']))
        uniq_samples = list(dict.fromkeys(rec['samples']))
        digest = short_hash('\n'.join(uniq_entries))
        n = len(uniq_samples)
        if rec['absent']:
            summary = f'file absent in target, {n} dropped {"line" if n == 1 else "lines"}'
        else:
            summary = f'{n} dropped {"line" if n == 1 else "lines"} from {from_v}'
        out.append((from_v, to_v, path, summary, digest, uniq_samples))
    return out


def cmd_list(args):
    src_a = resolve_lean_src(args.ver_a, explicit=args.src_a)
    src_b = resolve_lean_src(args.ver_b, explicit=args.src_b)
    va = toolchain_version(args.ver_a)
    vb = toolchain_version(args.ver_b)
    items = compute_drift(va, vb, src_a, src_b, rev=args.rev)
    if args.tsv:
        for kind, name, _lfile, _chg, da, db, chash, _rpaths in items:
            print(f'{va}\t{vb}\t{kind}\t{name}\t{da}\t{db}\t{chash}\tTODO')
    else:
        for kind, name, lfile, chg, da, db, chash, rpaths in items:
            print(f'{kind:10s} {chg:10s} {name}  ({lfile})  [{da}->{db} code={chash}]  {",".join(rpaths[:3])}')
        print(f'# {len(items)} drifting/unresolved items between {va} and {vb}', file=sys.stderr)
    return 0


def cmd_check(args):
    base = git('rev-parse', '--verify', f'{args.base}^{{commit}}').strip()
    head = git('rev-parse', '--verify', f'{args.head}^{{commit}}').strip()
    target, pairs, merges = cross_version_merges(base, head)
    if not pairs:
        return 0
    reviewed = load_review_tsv(head)
    missing = []
    stale = []
    for from_v, to_v in pairs:
        src_a = resolve_lean_src(from_v, src_root=args.src_root, allow_install=args.install)
        src_b = resolve_lean_src(to_v, src_root=args.src_root, allow_install=args.install)
        items = compute_drift(from_v, to_v, src_a, src_b, rev=head)
        for kind, name, lfile, chg, da, db, chash, _rpaths in items:
            row = reviewed.get((from_v, to_v, kind, name))
            if row is None:
                missing.append((from_v, to_v, kind, name, lfile, chg, da, db, chash, []))
            else:
                r_da, r_db, r_chash, r_res = row
                if not r_res or r_res == 'TODO':
                    missing.append((from_v, to_v, kind, name, lfile, chg, da, db, chash, []))
                elif (r_da, r_db, r_chash) != (da, db, chash):
                    stale.append((from_v, to_v, kind, name, lfile, chg, da, db, chash, r_da, r_db, r_chash, []))

    for from_v, to_v, path, summary, chash, samples in compute_dropped(base, head, target=target, merges=merges):
        row = reviewed.get((from_v, to_v, 'dropped', path))
        if row is None:
            missing.append((from_v, to_v, 'dropped', path, path, summary, '-', '-', chash, samples))
        else:
            r_da, r_db, r_chash, r_res = row
            if not r_res or r_res == 'TODO':
                missing.append((from_v, to_v, 'dropped', path, path, summary, '-', '-', chash, samples))
            elif (r_da, r_db, r_chash) != ('-', '-', chash):
                stale.append((from_v, to_v, 'dropped', path, path, summary, '-', '-', chash, r_da, r_db, r_chash, samples))

    if not missing and not stale:
        return 0
    print(
        f'lean-drift: cross-version merge or toolchain change ({", ".join(f"{a}->{b}" for a, b in pairs)}) '
        f'has unreviewed Lean-version drift items in {REVIEW_TSV}:',
        file=sys.stderr,
    )
    for from_v, to_v, kind, name, lfile, chg, da, db, chash, samples in missing:
        print(f'  UNREVIEWED {kind:10s} {name} ({lfile}, {chg})', file=sys.stderr)
        for s in samples[:5]:
            print(f'      {s}', file=sys.stderr)
        if len(samples) > 5:
            print(f'      ... +{len(samples) - 5} more', file=sys.stderr)
        print(f'    {from_v}\t{to_v}\t{kind}\t{name}\t{da}\t{db}\t{chash}\t<resolution>', file=sys.stderr)
    for from_v, to_v, kind, name, lfile, chg, da, db, chash, r_da, r_db, r_chash, samples in stale:
        why = []
        if (r_da, r_db) != (da, db):
            why.append(f'lean {r_da}->{r_db} != {da}->{db}')
        if r_chash != chash:
            why.append(f'rust {r_chash} != {chash}')
        print(f'  STALE      {kind:10s} {name} ({lfile}, {", ".join(why)})', file=sys.stderr)
        for s in samples[:5]:
            print(f'      {s}', file=sys.stderr)
        if len(samples) > 5:
            print(f'      ... +{len(samples) - 5} more', file=sys.stderr)
        print(f'    {from_v}\t{to_v}\t{kind}\t{name}\t{da}\t{db}\t{chash}\t<resolution>', file=sys.stderr)
    return 1


def main():
    p = argparse.ArgumentParser(description='Detect Lean-version drift across leap overrides, views, ports and options.')
    sub = p.add_subparsers(dest='cmd', required=True)

    p_list = sub.add_parser('list', help='List drifting/unresolved items between two Lean versions')
    p_list.add_argument('ver_a')
    p_list.add_argument('ver_b')
    p_list.add_argument('--rev', default='HEAD', help='Git revision to inspect (reads overrides, views, ports TSV, and Rust sources at REV)')
    p_list.add_argument('--src-a', default=None)
    p_list.add_argument('--src-b', default=None)
    p_list.add_argument('--tsv', action='store_true')
    p_list.set_defaults(func=cmd_list)

    p_check = sub.add_parser('check', help='Verify cross-version merges / toolchain bumps against bench/gate/lean-drift.tsv')
    p_check.add_argument('base')
    p_check.add_argument('head')
    p_check.add_argument('--src-root', default=None)
    p_check.add_argument('--install', action='store_true', help='Install missing Lean toolchains via elan')
    p_check.set_defaults(func=cmd_check)

    args = p.parse_args()
    return args.func(args)


if __name__ == '__main__':
    sys.exit(main())
