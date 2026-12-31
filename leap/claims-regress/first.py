"""first.py LEAP CLAIM RELEASES OUT: the first use of the module VLean, which leap brings along, in new projects in the new
directory OUT, each with a cache of its own that is empty: in an editor, saved or not, in a file that is in no library, and where a
project has a VLean of its own or the name for something else. RELEASES has two installations, `old` and `new`, of which `new` has
no working verifier, and the link `current` to `old`."""
import os, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.dont_write_bytecode = True
from lsp import Editor
leap, claim, releases, out = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4])
real = os.environ.get('ELAN_HOME') or os.path.expanduser('~/.elan')
TOML = 'name = "{name}"\ndefaultTargets = ["P"]\n\n[[lean_lib]]\nname = "P"\nglobs = ["P.+"]\n'
LEAN = 'import Lake\nopen Lake DSL\npackage p\n@[default_target] lean_lib P where\n  globs := #[.submodules `P]\n'
CLAIM = 'import VLean\ndef double (n : Nat) : Nat := n + n\nsuccinct theorem double_even (n : Nat) : double n % 2 = 0 from "double_even.vclaim"\n#print axioms double_even\n'
PROVED = "'double_even' depends on axioms: [propext, Quot.sound, VLean.sound]"
OWN = 'import VLean\n#eval s!"VLean {VLean.mine}"\n'
WIDGET = 'import VLean\nimport VLean.Widget\n#eval s!"VLean {VLean.mine + VLean.widget}"\n'


class Project:
    def __init__(self, case, files, lakefile=TOML.format(name='p')):
        self.dir, home = out / case / 'p', out / case / 'home'
        home.mkdir(parents=True)
        self.env = {**os.environ, 'HOME': str(home), 'ELAN_HOME': real}
        for path, text in {'lakefile.lean' if lakefile == LEAN else 'lakefile.toml': lakefile, 'lean-toolchain': 'leanprover/lean4:v4.37.0\n', **files}.items():
            (self.dir / path).parent.mkdir(parents=True, exist_ok=True)
            (self.dir / path).write_text(text)
        for folder in [self.dir, self.dir / 'P']: folder.mkdir(exist_ok=True); shutil.copy(claim, folder / 'double_even.vclaim')

    def run(self, *args):
        done = subprocess.run([leap, '-d', self.dir, *args], env=self.env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        return done.returncode, done.stdout

    def built(self, wants, *args):
        code, said = self.run(*args)
        assert code == 0 and wants in said, f'leap {" ".join(args)}: {code}\n{said}'


def saved(p):
    with Editor(p, leap, 'serve') as editor: editor.shows(PROVED, 'P/A.lean')
def unsaved(p):
    with Editor(p, leap, 'serve') as editor: editor.shows(PROVED, 'P/A.lean', CLAIM)
def loose(p): p.built(PROVED, 'lean', 'Loose.lean')
def loose_in_an_editor(p):
    with Editor(p, leap, 'serve') as editor: editor.shows(PROVED, 'Loose.lean')
def target(p): p.built('Built VLean', 'build', 'VLean')
def fetched(p):
    """In a project with no other dependency, nothing is asked of the cache's server."""
    code, said = p.run('build')
    assert code == 0 and PROVED in said and 'leap cache' not in said, said
def own(p, wants):
    with Editor(p, leap, 'serve') as editor: editor.shows(wants, 'P/A.lean')
    p.built(wants, 'build')
def package(p):
    with Editor(p, leap, 'serve') as editor:
        editor.shows(PROVED, 'P/A.lean')
        editor.shows(PROVED, 'Loose.lean')
    p.built(PROVED, 'build')
    p.built(PROVED, 'lean', 'Loose.lean')
def unused(p):
    p.built('', 'build')
    with Editor(p, leap, 'serve') as editor: editor.open('P/A.lean')
    found = [str(f) for f in (p.dir / '.lake').rglob('*') if not f.is_symlink() and ('VLean' in str(f) or f.is_file() and b'VLean' in f.read_bytes())]
    assert not found, f'traces of VLean: {found}'
    assert not (out / 'unused/home/.cache/leap/vlean').exists(), 'the sources of VLean were written'
def updated(p):
    with Editor(p, releases / 'current/leap', 'serve') as editor:
        editor.open('P/B.lean')
        (releases / 'next').symlink_to('new'); (releases / 'next').rename(releases / 'current')
        editor.shows(PROVED, 'P/A.lean')
    with Editor(p, releases / 'current/leap', 'serve') as editor:
        shown = editor.open('P/A.lean')
        assert any('could not verify the claim' in d['message'] for d in shown), f'the new release: {shown}'


A, OF_VLEAN = {'P/A.lean': CLAIM}, '\n[[lean_lib]]\nname = "VLean"\n'
CASES = {
    'saved': (saved, A), 'unsaved': (unsaved, {'P/A.lean': 'def x := 1\n'}),
    'loose': (loose, {'P/A.lean': '', 'Loose.lean': CLAIM}), 'loose-editor': (loose_in_an_editor, {'P/A.lean': '', 'Loose.lean': CLAIM}),
    'target': (target, {'P/A.lean': ''}),
    'lakefile-lean': (saved, A, LEAN), 'lakefile-lean-unsaved': (unsaved, {'P/A.lean': ''}, LEAN), 'lakefile-lean-loose': (loose, {'P/A.lean': '', 'Loose.lean': CLAIM}, LEAN),
    'own-library': (lambda p: own(p, 'VLean 3'), {'P/A.lean': WIDGET, 'VLean.lean': 'def VLean.mine := 1\n', 'VLean/Widget.lean': 'def VLean.widget := 2\n'}, TOML.format(name='p') + OF_VLEAN),
    'own-file': (lambda p: own(p, 'VLean 1'), {'P/A.lean': OWN, 'VLean.lean': 'def VLean.mine := 1\n'}, TOML.format(name='p') + OF_VLEAN),
    # A library for one module below the name, beside the module that leap brings along.
    'beside': (lambda p: own(p, PROVED), {'P/A.lean': CLAIM.replace('import VLean\n', 'import VLean\nimport VLean.Widget\n'), 'VLean/Widget.lean': 'def VLean.widget := 2\n'},
               TOML.format(name='p') + '\n[[lean_lib]]\nname = "Widgets"\nroots = ["VLean.Widget"]\n'),
    'package': (package, {**A, 'Loose.lean': CLAIM}, TOML.format(name='VLean')),
    'cache': (fetched, A),
    'unused': (unused, {'P/A.lean': 'def x := 1\n'}),
    'updated': (updated, {**A, 'P/B.lean': 'def x := 1\n'}),
}


def case(name):
    check, *project = CASES[name]
    try: check(Project(name, *project))
    except Exception as e: return f'{name}: {type(e).__name__}: {e}', False
    return f'{name}: ok', True


out.mkdir()
with ThreadPoolExecutor(4) as pool: results = list(pool.map(case, CASES))
for said, _ in results: print(said)
sys.exit(not all(ok for _, ok in results))
