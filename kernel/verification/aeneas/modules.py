#!/usr/bin/env python3
"""Keep the proof tree in Lean's module system.

`modules.py [FILE...]` converts non-module proof files (default: `Proof.lean` and every file under `Proof/` outside
`Proof/Audit/`) to modules: a `module` header, `public import`s and an `@[expose] public section`, so that downstream
files can unfold their definitions while theorem bodies stay private and proof-body edits rebuild only the edited
file. Files that are already modules are left alone. The axiom audit under `Proof/Audit/` stays non-module, so it sees
every proof body.

A module sees only the exposed parts of the library modules it imports. A proof that unfolds an unexposed library
definition needs `import all` of the module defining it; add that by hand where the build reports it (for example
"Expected a definition with an exposed body"). A blanket `import all` of the libraries is not an option: it slows
elaboration by an order of magnitude.

To bring a branch with non-module files onto a converted trunk, convert the branch first so that both sides of the
merge agree: `git checkout origin/kernel-proof -- kernel/verification/aeneas/modules.py
kernel/verification/aeneas/lean/Proof/Artifact/Aliases.lean`, run `python3 ../modules.py` in the Lean project, commit,
then merge the trunk.
"""

from pathlib import Path
import re
import sys

LEAN = Path(__file__).resolve().parent / "lean"
IMPORT = re.compile(r"(?:(public|private)\s+)?(?:(meta)\s+)?import\s+(all\s+)?([^\s]+)")


def skip_trivia(source, index):
    """Skip whitespace, line comments and (nested) block comments that are not doc comments."""
    while index < len(source):
        if source[index].isspace():
            index += 1
        elif source.startswith("--", index):
            end = source.find("\n", index)
            index = len(source) if end < 0 else end + 1
        elif source.startswith("/-", index) and not source.startswith(("/--", "/-!"), index):
            depth, index = 1, index + 2
            while depth and index < len(source):
                if source.startswith("/-", index):
                    depth, index = depth + 1, index + 2
                elif source.startswith("-/", index):
                    depth, index = depth - 1, index + 2
                else:
                    index += 1
        else:
            break
    return index


def header(source):
    """Whether the source is a module, and the modules it imports."""
    index = skip_trivia(source, 0)
    module = re.match(r"module\b", source[index:]) is not None
    if module:
        index = skip_trivia(source, index + len("module"))
    if re.match(r"prelude\b", source[index:]):
        index = skip_trivia(source, index + len("prelude"))
    imports = []
    while match := IMPORT.match(source, index):
        imports.append(match.group(4))
        index = skip_trivia(source, match.end())
    return module, imports


# Conversion

META_COMMAND = re.compile(r"^(?:(?:scoped|local)\s+)?(?:elab|elab_rules|initialize)\b", re.M)
META_TYPES = (r"(?<![\w.])(?:Lean\.(?:Meta\.|Elab\.(?:Tactic\.|Term\.|Command\.)?)?)?"
              r"(?:MetaM|TacticM|TermElabM|CommandElabM|CoreM|MacroM|Syntax|TSyntax|MVarId|FVarId|LocalDecl)\b"
              r"|\bLean\.(?:Expr|Name)\b")
DEFINITION = re.compile(
    r"^((?:@\[[^\]]*\]\s*)?(?:(?:private|protected)\s+)?)((?:noncomputable\s+)?(?:partial\s+)?def\s[^\n]*)", re.M)
DECLARATION = re.compile(
    r"^(?:@\[[^\]\n]*\]\s*)?((?:(?:private|protected|noncomputable|partial|unsafe|nonrec|meta|scoped|local)\s+)*)"
    r"(theorem|lemma|def|abbrev|instance|structure|inductive|opaque|class|macro|macro_rules|elab|elab_rules|syntax"
    r"|notation)\b\s*([^\s({:\[]*)", re.M)


def mark_meta(source):
    """Elaborator code runs at compile time: its helper definitions and the extensions it reads are `meta`."""
    def meta(match):
        if re.search(META_TYPES, match.group(2)) or re.search(r":=\s*`", match.group(2)):
            return match.group(1) + "meta " + match.group(2)
        return match.group(0)
    return re.sub(r"^initialize ", "meta initialize ", DEFINITION.sub(meta, source), flags=re.M)


def blank_comments(source):
    """The source with comments replaced by spaces (positions kept)."""
    return re.sub(r"/-.*?-/|--[^\n]*", lambda m: re.sub(r"[^\n]", " ", m.group(0)), source, flags=re.S)


def statement(text):
    """A theorem's text up to its proof: the first `:=` that does not bind a `let`, a `have` or a named argument."""
    for match in re.finditer(r":=", text):
        line = text[text.rfind("\n", 0, match.start()) + 1:match.start()]
        if not re.search(r"\b(?:let|have)\b|\(\s*[\w'.]+\s*$", line):
            return text[:match.start()]
    return text


def publish_privates(source):
    """Drop `private` from declarations that a public statement, an exposed definition body or a macro refers to,
    directly or through other such declarations: an exported term may only mention public declarations, and a macro
    expands in importing files. Compile-time (`meta`) helpers stay private."""
    code = blank_comments(source)
    matches = list(DECLARATION.finditer(code))
    declarations = []
    for i, match in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else len(code)
        declarations.append((match, code[match.start():end]))
    private = {}
    for match, _ in declarations:
        modifiers = match.group(1).split()
        if "private" in modifiers and "meta" not in modifiers and match.group(3):
            private.setdefault(match.group(3), []).append(match)
    exported, changed = set(), True
    while changed:
        changed = False
        for match, text in declarations:
            if "private" in match.group(1).split() and match.group(3) not in exported:
                continue
            kind = match.group(2)
            region = statement(text) if kind in ("theorem", "lemma") else text
            for name, private_match in private.items():
                if name in exported:
                    continue
                if kind in ("theorem", "lemma") and all(m.group(2) in ("theorem", "lemma") for m in private_match):
                    continue
                short = name.split(".")[-1]
                dotted = r"|(?<=[\w'»)]\.)" + re.escape(short)
                if re.search(r"(?:(?<![\w.'])(?:" + re.escape(name) + "|" + re.escape(short) + ")" + dotted + r")(?![\w'])",
                             region):
                    exported.add(name)
                    changed = True
    for start in sorted((match.start(1) for name in exported for match in private[name]), reverse=True):
        source = source[:start] + re.sub(r"\bprivate\s+", "", source[start:], count=1)
    return source


def expose_generated_definitions(source):
    """Definitions that elaborators add with `addDecl` are exported as axioms unless forced to be exposed."""
    out, index = [], 0
    for match in re.finditer(r"\baddDecl \(\.defnDecl\b", source):
        depth, end = 0, match.start() + len("addDecl ")
        while True:
            depth += {"(": 1, ")": -1}.get(source[end], 0)
            end += 1
            if depth == 0:
                break
        out.append(source[index:end] + " (forceExpose := true)")
        index = end
    return "".join(out) + source[index:]


ALIASES_MODULE = "Proof.Artifact.Aliases"


def shared_aliases():
    """The `abbrev NAME := VALUE` lines of `Proof/Artifact/Aliases.lean`."""
    source = (LEAN / "Proof" / "Artifact" / "Aliases.lean").read_text()
    return dict(re.findall(r"^abbrev (\S+) := (.*)$", source, re.M))


def hoist_aliases(source):
    """An artifact proof's private copy of a shared alias becomes an import of the shared one: as public
    declarations, the copies would clash."""
    aliases = shared_aliases()
    out, namespaces = [], []
    for line in source.splitlines(keepends=True):
        if match := re.match(r"namespace (\S+)", line):
            namespaces.append(match.group(1))
        elif (match := re.match(r"end (\S+)", line)) and namespaces and namespaces[-1] == match.group(1):
            namespaces.pop()
        copy = re.match(r"private abbrev (\S+) := (.*)$", line)
        if not (copy and namespaces[-1:] == ["Kernel.Proof.Artifact"] and aliases.get(copy.group(1)) == copy.group(2).strip()):
            out.append(line)
    hoisted = "".join(out)
    if hoisted == source or f"import {ALIASES_MODULE}\n" in hoisted:
        return hoisted
    last = list(re.finditer(r"^import \S+\n", hoisted, re.M))[-1]
    return hoisted[:last.end()] + f"import {ALIASES_MODULE}\n" + hoisted[last.end():]


def convert(source):
    """The module form of a non-module file's source."""
    source = hoist_aliases(source)
    out, index, end_of_header = [], 0, 0
    while True:
        start = skip_trivia(source, index)
        match = IMPORT.match(source, start)
        if not match:
            break
        if match.group(1) or match.group(2) or match.group(3):
            raise ValueError("module import syntax in a non-module file")
        line_end = source.find("\n", match.end())
        line_end = len(source) if line_end < 0 else line_end
        out.append(source[index:start])
        out.append("public import " + source[match.start(4):line_end].strip())
        index = end_of_header = line_end
    lines = "".join(out).lstrip("\n")
    rest = source[end_of_header:].lstrip("\n")
    if META_COMMAND.search(rest):
        lines += "\npublic meta import Lean"
        rest = mark_meta(rest)
    rest = expose_generated_definitions(publish_privates(rest))
    return "module\n\n" + lines + "\n\n@[expose] public section\n\n" + rest


def proof_files():
    files = [LEAN / "Proof.lean"]
    for path in sorted((LEAN / "Proof").rglob("*.lean")):
        if path.relative_to(LEAN / "Proof").parts[0] != "Audit":
            files.append(path)
    return files


def convert_files(arguments):
    files = [Path(a).resolve() for a in arguments] or proof_files()
    converted = 0
    for path in files:
        source = path.read_text()
        if header(source)[0]:
            continue
        path.write_text(convert(source))
        converted += 1
    print(f"converted {converted} of {len(files)} files")


if __name__ == "__main__":
    convert_files(sys.argv[1:])
