"""off.py LEAP CLAIM OUT: `--no-vlean`, and `leap check` without it too, refuses exactly the commands whose modules or file reach the module VLean by their imports,
and names the module that imports it, whatever is built or cached. In the new directory OUT, each case with a cache of its own, over
the project `claims`, two of whose modules reach a claim, and `free`, which has none; both have the package `dep`."""
import json, os, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from types import SimpleNamespace
sys.dont_write_bytecode = True
from lsp import Editor
leap, claim, out = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
real = os.environ.get('ELAN_HOME') or os.path.expanduser('~/.elan')
TOML = 'name = "{0}"\ndefaultTargets = ["P"]\n\n[[require]]\nname = "dep"\npath = "../dep"\n\n[[lean_lib]]\nname = "P"\nglobs = ["P.+"]\n'
# What tells that a file was read to its end.
READ = '#eval "read"\n'
CLAIM = 'import Dep\nimport VLean\ndef double (n : Nat) : Nat := n + n\nsuccinct theorem double_even (n : Nat) : double n % 2 = 0 from "double_even.vclaim"\n' + READ
PLAIN = 'import Dep\ntheorem plain : dep = 1 := rfl\n' + READ
FILES = {
    'dep/lakefile.toml': 'name = "dep"\n\n[[lean_lib]]\nname = "Dep"\n', 'dep/Dep.lean': 'def dep := 1\n',
    'claims/lakefile.toml': TOML.format('claims'), 'claims/P/Claim.lean': CLAIM, 'claims/P/Plain.lean': PLAIN,
    'claims/P/Use.lean': 'import P.Claim\ntheorem use (n : Nat) : double n % 2 = 0 := double_even n\n' + READ,
    'claims/Free.lean': 'import P.Plain\nexample : dep = 1 := plain\n' + READ, 'claims/Uses.lean': 'import P.Use\nexample : double 2 % 2 = 0 := use 2\n' + READ,
    'claims/Itself.lean': CLAIM,
    'free/lakefile.toml': TOML.format('free'), 'free/P/Plain.lean': PLAIN, 'free/File.lean': PLAIN, 'free/Free.lean': 'import P.Plain\nexample : dep = 1 := plain\n' + READ,
}


class Case:
    def __init__(self, name):
        self.name, self.dir, self.wrong, self.step = name, out / name, [], 0
        self.env = {**os.environ, 'HOME': str(self.dir / 'home'), 'ELAN_HOME': real}
        (self.dir / 'home').mkdir(parents=True)
        for path, text in FILES.items():
            (self.dir / path).parent.mkdir(parents=True, exist_ok=True)
            (self.dir / path).write_text(text)
        for project in 'dep', 'claims', 'free': (self.dir / project / 'lean-toolchain').write_text('leanprover/lean4:v4.37.0\n')
        for folder in 'claims', 'claims/P': shutil.copy(claim, self.dir / folder / 'double_even.vclaim')

    def run(self, wants, project, *args):
        """WANTS: `ok`, `cached` when nothing is to be built either, `refused`, a sentence that the refusal has, or else the file that it names."""
        done = subprocess.run([leap, '-d', self.dir / project, *args], env=self.env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        self.step += 1
        if wants in ('ok', 'cached'): right = done.returncode == 0 and not (wants == 'cached' and re.search(r'Built|Building', done.stdout))
        else: right = done.returncode == 1 and (wants == 'refused' or (wants if ' ' in wants else f'error: {wants} imports `VLean`') in done.stdout)
        if not right: self.wrong.append(f'step {self.step}, {project}: leap {" ".join(args)}: {done.returncode}, expected {wants}\n{done.stdout[-1500:]}')

    def opens(self, wants, project, file, text=None, *options):
        """What an editor shows of a file, or of TEXT in place of it, which is not saved: all of it without an error, or else one that names WANTS."""
        self.step += 1
        try:
            with Editor(SimpleNamespace(dir=self.dir / project, env=self.env), leap, *options, 'serve') as editor: shown = editor.open(file, text)
        except Exception as e: shown = [{'severity': 1, 'message': f'{type(e).__name__}: {e}'}]
        errors = [d['message'] for d in shown if d['severity'] == 1]
        if errors or not any(d['message'].strip() == '"read"' for d in shown) if wants == 'ok' else not any(f'{wants} imports `VLean`' in e for e in errors):
            self.wrong.append(f'step {self.step}, {project}: {file} in an editor{" with other text" * (text is not None)}, expected {wants}: {len(shown)} messages\n' + '\n'.join(errors)[-1500:])

    def builds(self):
        """What is refused of the project `claims`, and what is not."""
        for wants, *targets in ['ok', '+P.Plain'], [C, '+P.Claim'], [C, '+P.Use'], [C], [C, '+P.Plain', '+P.Use'], ['cached', '+P.Plain']:
            self.run(wants, 'claims', '--no-vlean', 'build', *targets)

    def files(self):
        """The same of files. `lean` builds what they import, and `env lean` takes what was built without vlean."""
        for wants, file in ('ok', 'P/Plain.lean'), ('ok', 'Free.lean'), (C, 'Uses.lean'), (C, 'P/Use.lean'), ('Itself.lean', 'Itself.lean'), (C, C):
            self.run(wants, 'claims', '--no-vlean', 'lean', file)
        self.run('ok', 'claims', '--no-vlean', 'build', '+P.Plain')
        for wants, file in ('ok', 'P/Plain.lean'), ('ok', 'Free.lean'), ('refused', 'Uses.lean'), ('refused', 'P/Use.lean'), ('refused', 'Itself.lean'), ('refused', C):
            self.run(wants, 'claims', '--no-vlean', 'env', 'lean', file)

    def with_vlean(self):
        """What a build with vlean made is there."""
        for wants, *args in ['ok', 'env', 'lean', 'Uses.lean'], ['ok', 'lean', 'Uses.lean'], ['cached', 'build'], ['ok', 'lean', 'Itself.lean']: self.run(wants, 'claims', *args)


C = 'P/Claim.lean'
def off_first(c): c.builds(); c.run('ok', 'claims', 'build'); c.builds(); c.with_vlean()
def on_first(c): c.run('ok', 'claims', 'build'); c.builds(); c.with_vlean(); c.builds(); c.with_vlean()
def changed(c):
    """A module without a claim changes and is built without vlean: the others' builds with it stay, and its own is taken."""
    c.run('ok', 'claims', 'build')
    with open(c.dir / 'claims/P/Plain.lean', 'a') as f: f.write('theorem more : dep = 1 := rfl\n')
    c.run('ok', 'claims', '--no-vlean', 'build', '+P.Plain')
    c.with_vlean()
def vlean_first(check, c):
    """The same with a dependency whose name comes after `VLean`: a set has its modules in the order of their names."""
    (c.dir / 'dep/Dep.lean').rename(c.dir / 'dep/Zep.lean')
    for file in [*c.dir.rglob('*.lean'), c.dir / 'dep/lakefile.toml']: file.write_text(file.read_text().replace('Dep', 'Zep'))
    check(c)
def on_first_vlean_first(c): vlean_first(on_first, c)
def changed_vlean_first(c): vlean_first(changed, c)
def files(c): c.run('ok', 'claims', 'build'); c.files(); c.with_vlean(); c.files(); c.with_vlean()
def files_after_a_refusal(c): c.run('ok', 'claims', 'build'); c.run(C, 'claims', '--no-vlean', 'build'); c.with_vlean(); c.files()
def editor(c):
    """The plan of a refused build of all is kept, and so is the set with a claim that a build with vlean made of its dependencies, once
    the times of its files are old enough to tell."""
    c.run('ok', 'claims', 'build'); time.sleep(2.5); c.run('cached', 'claims', 'build')
    c.run('ok', 'claims', '--no-vlean', 'build', '+P.Plain'); c.run(C, 'claims', '--no-vlean', 'build')
    off = '--no-vlean'
    c.opens('ok', 'claims', 'P/Plain.lean', None, off)
    c.opens('ok', 'claims', 'Free.lean', None, off)
    c.opens('ok', 'claims', 'P/Plain.lean', 'example := 1\n' + READ, off)
    c.opens(C, 'claims', 'P/Plain.lean', 'import Dep\nimport P.Use\n', off)
    c.opens('P/Plain.lean', 'claims', 'P/Plain.lean', 'import Dep\nimport VLean\n', off)
    for wants, file in (C, 'Uses.lean'), (C, 'P/Use.lean'), (C, C), ('Itself.lean', 'Itself.lean'): c.opens(wants, 'claims', file, None, off)
    c.opens('ok', 'free', 'File.lean', None, off)
    for file in 'P/Plain.lean', 'P/Claim.lean', 'Uses.lean', 'Itself.lean': c.opens('ok', 'claims', file)
    c.with_vlean()
def named_as_a_library(c):
    """An import is a module, also when a library has its name, of which another module reaches a claim. Each command comes first to a project."""
    def project(name, value):
        for path, text in {'lakefile.toml': 'name = "example"\ndefaultTargets = ["P"]\n\n[[lean_lib]]\nname = "P"\nglobs = ["P", "P.+"]\n', 'P.lean': f'def result := {value}\n',
                'P/Claim.lean': 'import VLean\n', 'P/quoted-name.lean': f'def quoted := {value}\n',
                'Loose.lean': 'import P\nimport P.«quoted-name»\n#eval result + quoted\n' + READ, 'Bad.lean': 'import P.Claim\n', 'lean-toolchain': 'leanprover/lean4:v4.37.0\n'}.items():
            (c.dir / name / path).parent.mkdir(parents=True, exist_ok=True)
            (c.dir / name / path).write_text(text)
        return name
    off = '--no-vlean'
    file = lambda name, file: str(c.dir / name / file)
    p = project('setup', 1); c.run('ok', p, off, 'setup-file', file(p, 'Loose.lean')); c.run(C, p, off, 'setup-file', file(p, 'Bad.lean'))
    p = project('lean', 2); c.run('ok', p, off, 'lean', 'Loose.lean'); c.run(C, p, off, 'lean', 'Bad.lean')
    p = project('editor', 3); c.opens('ok', p, 'Loose.lean', None, off); c.opens(C, p, 'Bad.lean', None, off)
    p = project('targets', 4); c.run(C, p, off, 'build', 'P'); c.run('ok', p, off, 'build', '+P', '+P.«quoted-name»'); c.run('ok', p, off, 'env', 'lean', 'Loose.lean')
    # The same once all is built with vlean, and refused without it.
    c.run('ok', p, 'build'); c.run(C, p, off, 'build')
    c.run('ok', p, off, 'setup-file', file(p, 'Loose.lean')); c.run('ok', p, off, 'lean', 'Loose.lean'); c.opens('ok', p, 'Loose.lean', None, off)
    c.run(C, p, off, 'setup-file', file(p, 'Bad.lean')); c.run('cached', p, 'build')
def another_project(c):
    c.run('ok', 'claims', 'build')
    for args in ['lean', 'File.lean'], ['build'], ['lean', 'Free.lean']: c.run('ok', 'free', '--no-vlean', *args)
def another_project_on_and_off(c):
    # A file of the other project makes its dependencies' set ready, which is then a file's here too, and remembered.
    for args in ['build'], ['lean', 'Itself.lean'], ['lean', 'Itself.lean']: c.run('ok', 'claims', *args)
    c.run('ok', 'free', 'lean', 'File.lean')
    if not list((c.dir / 'free/.lake/leap/dep-memos').glob('*-wider.json')): c.wrong.append('the file did not take the set of the other project')
    for mode in ['--no-vlean'], [], ['--no-vlean']: c.run('ok', 'free', *mode, 'lean', 'File.lean')
    c.run('ok', 'free', 'build')
    # Without a claim there is one build, whichever way it was made.
    for mode in ['--no-vlean'], []:
        c.run('cached', 'free', *mode, 'build')
        for command in ['env', 'lean'], ['lean']: c.run('ok', 'free', *mode, *command, 'Free.lean')

def audit(c):
    """`leap check`, which refuses a module with a claim before anything opens the claim, and otherwise checks what it has built itself,
    also where the workspace's set has a claim. Its sandbox reads no package beside the project."""
    p = c.dir / 'audit'
    toml = lambda default: 'name = "audit"\ndefaultTargets = ["%s"]\n\n[[lean_lib]]\nname = "P"\nglobs = ["P.+"]\n\n[[lean_lib]]\nname = "Q"\n' % default
    q = 'theorem plain : 1 = 1 := rfl\n'
    for path, text in {'lakefile.toml': toml('P'), 'P/Claim.lean': CLAIM.replace('import Dep\n', ''), 'Q.lean': q, 'lean-toolchain': 'leanprover/lean4:v4.37.0\n',
            'lake-manifest.json': '{"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [], "name": "audit", "lakeDir": ".lake"}\n'}.items():
        (p / path).parent.mkdir(parents=True, exist_ok=True)
        (p / path).write_text(text)
    c.run('ok', 'audit', 'build', 'Q')
    for mode in ['--no-vlean'], []: c.run(C, 'audit', *mode, 'check')
    shutil.copy(claim, p / 'P/double_even.vclaim')
    # The claim holds now, and is refused all the same, before the kernel runs.
    c.run(C, 'audit', 'check')
    done = subprocess.run([leap, '-d', p, 'check', '--json'], env=c.env, stdin=subprocess.DEVNULL, capture_output=True, text=True)
    report = json.loads(done.stdout)['report']
    ran = [name for name, of in report['kernel_reports'].items() if of['judgement'] != 'skipped']
    if done.returncode != 1 or ran or f'{C} imports `VLean`' not in json.dumps(report['build_report']):
        c.wrong.append(f'check --json: {done.returncode}, ran {ran}\n{done.stdout[-1500:]}')
    (p / 'lakefile.toml').write_text(toml('Q'))
    c.run('ok', 'audit', 'build', 'P', 'Q')
    for mode in ['--no-vlean'], []: c.run('ok', 'audit', *mode, 'check')
    (p / 'Q.lean').write_text(q + 'axiom own : False\ntheorem wrong : False := own\n')
    for mode in ['--no-vlean'], []: c.run("Axiom 'own' is not permitted", 'audit', *mode, 'check')
    c.run('cached', 'audit', 'build', 'P')


CASES = [audit, off_first, on_first, on_first_vlean_first, changed, changed_vlean_first, files, files_after_a_refusal, editor, named_as_a_library, another_project, another_project_on_and_off]


def case(check):
    c = Case(check.__name__.replace('_', '-'))
    check(c)
    return f'{c.name}: ' + ('ok' if not c.wrong else f'{len(c.wrong)} of {c.step} steps are wrong\n' + '\n'.join(c.wrong)), not c.wrong


out.mkdir()
with ThreadPoolExecutor(4) as pool: results = list(pool.map(case, CASES))
for said, _ in results: print(said)
sys.exit(not all(good for _, good in results))
