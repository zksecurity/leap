#!/usr/bin/env python3
"""lean-drift.py: detect Lean-version drift in leap's native replacements, views, ports and options.

Commands:
  list VER_A VER_B [--rev REV] [--src-a DIR] [--src-b DIR] [--tsv]
      List every replaced Lean function (overrides.list + string-registered overrides + externs),
      data-structure view (views.list), native port (bench/gate/lean-ports.tsv), and referenced
      builtin option whose Lean source differs between VER_A and VER_B.

  check BASE HEAD [--src-root DIR]
      Landing guard (bench/gate/landing-guards.sh). Exits 0 immediately when HEAD, BASE, and every
      merge parent in BASE..HEAD target the same Lean toolchain (leap/lean-meta/lean-toolchain), so
      ordinary PRs incur almost no cost and need no toolchains installed. When BASE..HEAD bumps the
      Lean toolchain or merges a commit from another Lean toolchain, requires every drifting item
      for each (other_ver, target_ver) pair to have a matching reviewed row in
      bench/gate/lean-drift.tsv (matching Lean source digests and owning Rust code digest).
"""
import argparse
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

LEAN_ROOTS = ('Lean', 'Init', 'Std')
OWN_PREFIXES = ('Leap.', 'leap.')
COMMENT_TOKEN_RE = re.compile(r'\\.|"|/-|-/|--[^\n]*')

DECL_RE = re.compile(
    r'^(?P<indent>[ \t]*)'
    r'(?:@\[[^\]]*\]\s*)*'
    r'(?:(?:private|protected|public|partial|unsafe|noncomputable|nonrec|meta|scoped|local)\s+)*'
    r'(?P<kw>def|theorem|abbrev|instance|structure|inductive|class|opaque|'
    r'builtin_initialize|initialize|register_builtin_option|macro|syntax|elab|declare_syntax_cat)\s+'
    r'(?P<name>[^\s:(\[{]+)',
    re.M,
)
NS_RE = re.compile(r'^[ \t]*(namespace|section|end)(?:[ \t]+([^\s]+))?[ \t]*$')
STRUCT_KW = {'structure', 'inductive', 'class'}

# Matches string-registered overrides: rt.over*("Lean...", ...), externs t(_, "Lean..."),
# and table rows ("Lean...", fn_name) inside register() functions.
OVER_CALL_RE = re.compile(r'\.over(?:_typed|_specialized)?\s*\(\s*"((?:_private\.|Lean\.|Init\.|Std\.)[^"]+)"')
EXTERN_T_RE = re.compile(r'\bt\s*\(\s*"[^"]+"\s*,\s*"((?:_private\.|Lean\.|Init\.|Std\.)[^"]+)"')
TABLE_PAIR_RE = re.compile(r'\(\s*"((?:_private\.|Lean\.|Init\.|Std\.)[^"]+)"\s*,')
ARRAY_STR_RE = re.compile(r'"((?:_private\.|Lean\.|Init\.|Std\.)[^"]+)"')


def git(*args, cwd=None, check=True):
    return subprocess.run(
        ['git', *args], cwd=cwd, check=check, capture_output=True, text=True
    ).stdout


def git_show(rev, path, cwd=None):
    r = subprocess.run(
        ['git', 'show', f'{rev}:{path}'], cwd=cwd, capture_output=True, text=True
    )
    return r.stdout if r.returncode == 0 else None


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
        for candidate in (root / elan_name / 'src' / 'lean', root / toolchain_version(ver_or_tc) / 'src' / 'lean', root / toolchain_version(ver_or_tc)):
            if candidate.is_dir() and any((candidate / r).is_dir() for r in LEAN_ROOTS):
                return candidate
    if allow_install:
        tc = ver_or_tc.strip()
        if ':' not in tc:
            tc = f'leanprover/lean4:{tc}'
        subprocess.run(['elan', 'toolchain', 'install', '--no-self-update', tc], check=True)
        candidate = elan_home / 'toolchains' / elan_name / 'src' / 'lean'
        if candidate.is_dir():
            return candidate
    raise SystemExit(
        f'lean-drift: Lean source for {ver_or_tc} not found under {elan_home / "toolchains"} '
        f'(install with `elan toolchain install {ver_or_tc}` or pass --src-a/--src-b)'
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
    """Return dict of full_name -> (kw, normalized_body, rel) and list of (short_name, full_name)."""
    try:
        raw = path.read_text(encoding='utf-8')
    except OSError:
        return {}
    clean = strip_lean_comments(raw)
    lines = clean.splitlines(keepends=True)

    # Track namespace/section stack per character offset.
    offsets = []
    pos = 0
    for line in lines:
        offsets.append(pos)
        pos += len(line)

    # Build list of (offset, ns_stack_tuple) at every namespace/section/end line.
    ns_events = []
    stack = []  # list of ('ns', [parts]) or ('sec', name_or_None)
    for idx, line in enumerate(lines):
        m = NS_RE.match(line.rstrip('\r\n'))
        if not m:
            continue
        kw, arg = m.group(1), m.group(2)
        if kw == 'namespace' and arg:
            stack.append(('ns', arg.split('.')))
        elif kw == 'section':
            stack.append(('sec', arg.split('.') if arg else []))
        elif kw == 'end':
            if not arg:
                if stack:
                    stack.pop()
            else:
                parts = arg.split('.')
                while stack and parts:
                    kind, top = stack[-1]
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
        # Allow top-level declarations (indent == '') and declarations inside `mutual` blocks (2-space indent).
        if len(m.group('indent')) > 2:
            continue
        end = matches[i + 1].start() if i + 1 < len(matches) else len(clean)
        body = re.sub(r'\s+', ' ', clean[m.start():end]).strip()
        kw = m.group('kw')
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
    by_file = {}     # rel -> dict[full_name, list[(kw, body)]]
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
                            # Option names in Lean are the declared name stripped of any namespace prefix?
                            # Actually register_builtin_option uses the exact identifier given (not namespaced unless inside).
                            opt_m = re.search(r'register_builtin_option\s+([^\s:]+)', body)
                            if opt_m:
                                options[opt_m.group(1)] = (body, rel)
    return by_full, by_file, by_short, options


def normalize_override_name(name):
    """Map an IR override symbol name to (target_rel_or_None, base_lean_name)."""
    target_rel = None
    s = name
    # Strip specialization suffix: Foo._at_.Bar.spec_0 -> Foo
    s = re.sub(r'\._at_\..*$', '', s)
    # Strip compiler suffixes
    for suf in ('._redArg', '._boxed', '._impl', '._closed_0', '._cstage1', '._cstage2'):
        if s.endswith(suf):
            s = s[:-len(suf)]
    # Handle _private.<Mod>.0.<Decl>
    m = re.match(r'^_private\.(.+?)\.\d+\.(.+)$', s)
    if m:
        mod_path, decl = m.group(1), m.group(2)
        target_rel = mod_path.replace('.', '/') + '.lean'
        s = decl
    return target_rel, s


def parse_views_rs_blocks(text):
    """Split generated leap/lean-rt/src/views.rs into {lean_type: generated_section}."""
    if not text:
        return {}
    header_re = re.compile(r'^/// `([^`]+)`\n(?:pub (?:enum|struct|type) )', re.M)
    matches = list(header_re.finditer(text))
    blocks = {}
    for i, m in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else len(text)
        blocks[m.group(1)] = text[m.start():end]
    return blocks


def extract_leap_items(rev, cwd=None):
    """Extract overrides, views, ports, and referenced option strings at git revision `rev`."""
    # 1. overrides.list
    overrides = {}  # lean_symbol -> set[rust_path]
    ov_text = git_show(rev, OVERRIDES_LIST, cwd=cwd) or ''
    alias_to_sym = {}
    for line in ov_text.splitlines():
        line = line.split('#', 1)[0].strip()
        if not line:
            continue
        sym = line.split()[0]
        if sym.startswith(OWN_PREFIXES):
            continue
        overrides.setdefault(sym, set()).add(OVERRIDES_LIST)
        if ' as ' in line:
            _, alias = [x.strip() for x in line.split(' as ', 1)]
            alias_to_sym[alias] = sym
        else:
            alias = ''.join(part[:1].upper() + part[1:] for part in re.split(r'[._]+', sym) if part)
            alias_to_sym[alias] = sym

    scan_files = [
        p for p in (
            git_ls_tree(rev, 'leap/src/elab/lean_meta', cwd=cwd)
            + git_ls_tree(rev, 'leap/lean-rt/src/prims', cwd=cwd)
        )
        if p.endswith('.rs')
    ]
    for rel in scan_files:
        src = git_show(rev, rel, cwd=cwd) or ''
        for m in re.finditer(r'lean_rt::overrides::([A-Za-z0-9_]+)', src):
            sym = alias_to_sym.get(m.group(1))
            if sym and sym in overrides:
                overrides[sym].add(rel)
        for m in OVER_CALL_RE.finditer(src):
            overrides.setdefault(m.group(1), set()).add(rel)
        if rel.endswith('/externs.rs'):
            for m in EXTERN_T_RE.finditer(src):
                overrides.setdefault(m.group(1), set()).add(rel)
        if rel.endswith(('/env.rs', '/boundary.rs', '/env/compiler.rs')):
            # Scan register() function body for string-table registrations.
            reg_m = re.search(r'\bfn register\b', src)
            if reg_m:
                tail = src[reg_m.start():]
                for m in TABLE_PAIR_RE.finditer(tail):
                    overrides.setdefault(m.group(1), set()).add(rel)
                for m in re.finditer(r'for\s+n\s+in\s+\[([^\]]+)\]', tail):
                    for sm in ARRAY_STR_RE.finditer(m.group(1)):
                        overrides.setdefault(sm.group(1), set()).add(rel)

    # 2. views.list + generated layout block from views.rs + direct Rust users
    views = {}  # lean_type -> set[rust_path]
    view_alias = {}  # rust_alias -> lean_type
    vw_text = git_show(rev, VIEWS_LIST, cwd=cwd) or ''
    for line in vw_text.splitlines():
        line = line.split('#', 1)[0].strip()
        if not line:
            continue
        tokens = line.split()
        ty = tokens[0]
        if ty.startswith(OWN_PREFIXES):
            continue
        views.setdefault(ty, set()).add(VIEWS_LIST)
        if 'as' in tokens:
            idx = tokens.index('as')
            rust_name = tokens[idx + 1] if idx + 1 < len(tokens) else ty.rsplit('.', 1)[-1]
        else:
            rust_name = ty.rsplit('.', 1)[-1]
        view_alias[rust_name] = ty

    # 3. lean-ports.tsv
    ports = {}  # lean_file -> list[rust_path]
    pt_text = git_show(rev, PORTS_TSV, cwd=cwd) or ''
    for line in pt_text.splitlines():
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        lean_file, rust_paths = line.split('\t', 1)
        ports[lean_file] = [p.strip() for p in rust_paths.split(',') if p.strip()]

    # 4. Rust blobs under leap/src and non-generated leap/lean-rt/src (for options and view users)
    rust_files = [p for p in git_ls_tree(rev, 'leap/src', cwd=cwd) if p.endswith('.rs')]
    rt_files = [
        p for p in git_ls_tree(rev, 'leap/lean-rt/src', cwd=cwd)
        if p.endswith('.rs') and p not in (VIEWS_RS, 'leap/lean-rt/src/calls.rs', 'leap/lean-rt/src/overrides.rs')
    ]
    src_blobs = {p: (git_show(rev, p, cwd=cwd) or '') for p in rust_files}
    view_ref_re = re.compile(r'\b(?:views|lean)::([A-Z][A-Za-z0-9_]*)\b')
    for p, blob in list(src_blobs.items()) + [(p, git_show(rev, p, cwd=cwd) or '') for p in rt_files]:
        for m in view_ref_re.finditer(blob):
            ty = view_alias.get(m.group(1))
            if ty and ty in views:
                views[ty].add(p)

    views_blocks = parse_views_rs_blocks(git_show(rev, VIEWS_RS, cwd=cwd) or '')
    return overrides, views, views_blocks, ports, src_blobs


def decl_digest(entries):
    if not entries:
        return '-'
    norm = '\n'.join(f'{kw}:{rel}:{body}' for kw, body, rel in sorted(entries))
    return short_hash(norm)


def resolve_decl(name, by_full, by_file, by_short, target_rel=None):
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
        # Check parent function for `.go` / `.loop` / `.aux` where-locals (never fall back to a type decl).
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


def entry_code_hash(rev, paths, list_line=None, cwd=None):
    """Deterministic digest of a drifting item's owning Rust files/list entry at `rev`."""
    resolved = []
    for p in sorted(set(paths)):
        if p in (OVERRIDES_LIST, VIEWS_LIST):
            continue
        blob = git_show(rev, p, cwd=cwd)
        if blob is not None:
            resolved.append((p, blob))
        else:
            for sub in sorted(git_ls_tree(rev, p, cwd=cwd)):
                if sub.endswith('.rs'):
                    resolved.append((sub, git_show(rev, sub, cwd=cwd) or ''))
    if not resolved and list_line is None:
        return '-'
    h = hashlib.sha256()
    if list_line is not None:
        h.update(b'line\0')
        h.update(list_line.encode('utf-8'))
        h.update(b'\0')
    for p, blob in resolved:
        h.update(p.encode('utf-8'))
        h.update(b'\0')
        h.update(blob.encode('utf-8'))
        h.update(b'\0')
    return h.hexdigest()[:12]


def compute_drift(ver_a, ver_b, src_a, src_b, rev='HEAD', cwd=None):
    """Return sorted list of drifting items:
    (kind, name, lean_file, change, digest_a, digest_b, code_hash, rust_paths).
    """
    full_a, file_a, short_a, opts_a = load_lean_tree(src_a)
    full_b, file_b, short_b, opts_b = load_lean_tree(src_b)
    overrides, views, views_blocks, ports, src_blobs = extract_leap_items(rev, cwd=cwd)

    items = []

    # 1. Replaced functions (overrides)
    ov_lines = {}
    for line in (git_show(rev, OVERRIDES_LIST, cwd=cwd) or '').splitlines():
        s = line.split('#', 1)[0].strip()
        if s:
            ov_lines[s.split()[0]] = s
    for sym, rpaths in sorted(overrides.items()):
        trel, base = normalize_override_name(sym)
        ea = resolve_decl(base, full_a, file_a, short_a, trel)
        eb = resolve_decl(base, full_b, file_b, short_b, trel)
        da, db = decl_digest(ea), decl_digest(eb)
        if da != db:
            lfile = (eb or ea)[0][2] if (eb or ea) else (trel or '-')
            chg = 'new' if da == '-' else 'gone' if db == '-' else 'changed'
            chash = entry_code_hash(rev, rpaths, list_line=ov_lines.get(sym), cwd=cwd)
            items.append(('override', sym, lfile, chg, da, db, chash, sorted(rpaths)))

    # 2. Data-structure views (views.list)
    vw_lines = {}
    for line in (git_show(rev, VIEWS_LIST, cwd=cwd) or '').splitlines():
        s = line.split('#', 1)[0].strip()
        if s:
            vw_lines[s.split()[0]] = s
    for ty, rpaths in sorted(views.items()):
        trel, base = normalize_override_name(ty)
        ea = [e for e in resolve_decl(base, full_a, file_a, short_a, trel) if e[0] in STRUCT_KW]
        eb = [e for e in resolve_decl(base, full_b, file_b, short_b, trel) if e[0] in STRUCT_KW]
        if not ea and not eb:
            ea = resolve_decl(base, full_a, file_a, short_a, trel)
            eb = resolve_decl(base, full_b, file_b, short_b, trel)
        da, db = decl_digest(ea), decl_digest(eb)
        if da != db:
            lfile = (eb or ea)[0][2] if (eb or ea) else (trel or '-')
            chg = 'new' if da == '-' else 'gone' if db == '-' else 'changed'
            vblock = views_blocks.get(ty)
            meta_line = vw_lines.get(ty, '') + ('\n' + vblock if vblock else '')
            chash = entry_code_hash(rev, rpaths, list_line=meta_line, cwd=cwd)
            items.append(('view', ty, lfile, chg, da, db, chash, sorted(rpaths)))

    # 3. Native ports (lean-ports.tsv)
    for lfile, rpaths in sorted(ports.items()):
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
            chash = entry_code_hash(rev, rpaths, cwd=cwd)
            items.append(('port', lfile, lfile, chg, da, db, chash, sorted(rpaths)))

    # 4. Builtin options referenced in leap/src
    all_opts = sorted(set(opts_a) | set(opts_b))
    for opt in all_opts:
        ba = opts_a.get(opt)
        bb = opts_b.get(opt)
        da = short_hash(ba[0]) if ba else '-'
        db = short_hash(bb[0]) if bb else '-'
        if da == db:
            continue
        needle = f'"{opt}"'
        users = sorted(p for p, blob in src_blobs.items() if needle in blob)
        if not users:
            continue
        lfile = (bb or ba)[1]
        chg = 'new' if da == '-' else 'gone' if db == '-' else 'changed'
        chash = entry_code_hash(rev, users, cwd=cwd)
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


def foreign_toolchain_pairs(base, head, cwd=None):
    """Return sorted list of (other_ver, target_ver) pairs crossed in BASE..HEAD."""
    target_raw = git_show(head, TOOLCHAIN_FILE, cwd=cwd)
    if not target_raw:
        return []
    target = toolchain_version(target_raw)
    others = set()
    base_raw = git_show(base, TOOLCHAIN_FILE, cwd=cwd)
    if base_raw:
        bv = toolchain_version(base_raw)
        if bv != target:
            others.add(bv)
    merges = git('rev-list', '--merges', '--parents', f'{base}..{head}', cwd=cwd)
    for line in merges.splitlines():
        parts = line.split()
        mraw = git_show(parts[0], TOOLCHAIN_FILE, cwd=cwd)
        if not mraw or toolchain_version(mraw) != target:
            continue
        for parent in parts[1:]:
            praw = git_show(parent, TOOLCHAIN_FILE, cwd=cwd)
            if praw:
                pv = toolchain_version(praw)
                if pv != target:
                    others.add(pv)
    return [(o, target) for o in sorted(others)]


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
            print(f'{kind:8s} {chg:7s} {name}  ({lfile})  [{da}->{db} code={chash}]  {",".join(rpaths[:3])}')
        print(f'# {len(items)} drifting items between {va} and {vb}', file=sys.stderr)
    return 0


def cmd_check(args):
    base = git('rev-parse', '--verify', f'{args.base}^{{commit}}').strip()
    head = git('rev-parse', '--verify', f'{args.head}^{{commit}}').strip()
    pairs = foreign_toolchain_pairs(base, head)
    if not pairs:
        return 0
    reviewed = load_review_tsv(head)
    missing = []
    stale = []
    for from_v, to_v in pairs:
        src_a = resolve_lean_src(from_v, src_root=args.src_root, allow_install=not args.no_install)
        src_b = resolve_lean_src(to_v, src_root=args.src_root, allow_install=not args.no_install)
        items = compute_drift(from_v, to_v, src_a, src_b, rev=head)
        for kind, name, lfile, chg, da, db, chash, rpaths in items:
            row = reviewed.get((from_v, to_v, kind, name))
            if row is None:
                missing.append((from_v, to_v, kind, name, lfile, chg, da, db, chash))
            else:
                r_da, r_db, r_chash, r_res = row
                if not r_res or r_res == 'TODO':
                    missing.append((from_v, to_v, kind, name, lfile, chg, da, db, chash))
                elif (r_da, r_db, r_chash) != (da, db, chash):
                    stale.append((from_v, to_v, kind, name, lfile, chg, da, db, chash, r_da, r_db, r_chash))
    if not missing and not stale:
        return 0
    print(
        f'lean-drift: cross-version merge or toolchain change ({", ".join(f"{a}->{b}" for a, b in pairs)}) '
        f'has unreviewed Lean-version drift items in {REVIEW_TSV}:',
        file=sys.stderr,
    )
    for from_v, to_v, kind, name, lfile, chg, da, db, chash in missing:
        print(f'  UNREVIEWED {kind:8s} {name} ({lfile}, {chg})', file=sys.stderr)
        print(f'    {from_v}\t{to_v}\t{kind}\t{name}\t{da}\t{db}\t{chash}\t<resolution>', file=sys.stderr)
    for from_v, to_v, kind, name, lfile, chg, da, db, chash, r_da, r_db, r_chash in stale:
        why = []
        if (r_da, r_db) != (da, db):
            why.append(f'lean {r_da}->{r_db} != {da}->{db}')
        if r_chash != chash:
            why.append(f'rust {r_chash} != {chash}')
        print(f'  STALE      {kind:8s} {name} ({lfile}, {", ".join(why)})', file=sys.stderr)
        print(f'    {from_v}\t{to_v}\t{kind}\t{name}\t{da}\t{db}\t{chash}\t<resolution>', file=sys.stderr)
    return 1


def main():
    p = argparse.ArgumentParser(description='Detect Lean-version drift across leap overrides, views, ports and options.')
    sub = p.add_subparsers(dest='cmd', required=True)

    p_list = sub.add_parser('list', help='List drifting items between two Lean versions')
    p_list.add_argument('ver_a')
    p_list.add_argument('ver_b')
    p_list.add_argument('--rev', default='HEAD')
    p_list.add_argument('--src-a', default=None)
    p_list.add_argument('--src-b', default=None)
    p_list.add_argument('--tsv', action='store_true')
    p_list.set_defaults(func=cmd_list)

    p_check = sub.add_parser('check', help='Verify cross-version merges / toolchain bumps against bench/gate/lean-drift.tsv')
    p_check.add_argument('base')
    p_check.add_argument('head')
    p_check.add_argument('--src-root', default=None)
    p_check.add_argument('--no-install', action='store_true')
    p_check.set_defaults(func=cmd_check)

    args = p.parse_args()
    return args.func(args)


if __name__ == '__main__':
    sys.exit(main())
