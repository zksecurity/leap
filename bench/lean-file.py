#!/usr/bin/env python3
"""lean-file.py stock|RELEASE warm-up|filled|new DIR OUT.json: how long `lean FILE` takes on a small file without a project, by stock Lean (elan's `lean`) or
by the extracted leap release RELEASE: the mean over FILES, each with a line of its own at every run, as after an edit. DIR is the arm's own directory: warm-up
makes a home there and fills it, and the page cache, with a round over FILES; filled then measures ROUNDS rounds in that home, new as many with a new home at each run.
OUT.json has the seconds of each round (rounds) and the middle one (wallSeconds). A run is timed until its process ends; what it leaves going ends before the next one starts, so that one
run is alive at a time, and after warm-up none."""
import ctypes
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import time

ROUNDS = 9
LEFT = 60.0  # how long what a run leaves going may take
PR_SET_CHILD_SUBREAPER = 36
FILES = ('''def clamp (x lo hi : Int) : Int := if x < lo then lo else if x > hi then hi else x

theorem clamp_ge (x lo hi : Int) (h : lo ≤ hi) : lo ≤ clamp x lo hi := by
  unfold clamp; split <;> (try split) <;> omega
''', '''def g (a b : Nat) : Nat := if h : b = 0 then a else g b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

example : g 0 0 = 0 := by unfold g; simp
''', '''theorem one : 1 + 1 = 2 := rfl
''')


def until_alone():
    """Every process that the last run left has ended: orphans are this process's children (main's prctl)."""
    end = time.monotonic() + LEFT
    while True:
        try:
            left, _ = os.waitpid(-1, os.WNOHANG)
        except ChildProcessError:
            return
        if not left:
            if time.monotonic() > end:
                sys.exit(f'lean-file.py: a run left a process that goes on after {LEFT:.0f} s')
            time.sleep(.01)


def main(arm, what, at, out):
    if ctypes.CDLL(None, use_errno=True).prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) != 0:
        sys.exit('lean-file.py: no subreaper')
    user, version = Path.home(), (Path.home() / 'code/leap-scratch/ml-check/lean-toolchain').read_text()
    lean = user / '.elan/bin/lean' if arm == 'stock' else Path(arm).resolve() / 'bin/lean'
    work = at / 'work'
    work.mkdir(parents=True, exist_ok=True)
    (work / 'lean-toolchain').write_text(version)

    def new_home(name):
        """An empty home, but for the release's own toolchain, which its first use would download."""
        toolchains = at / name / '.cache/leap/toolchains'
        toolchains.mkdir(parents=True)
        if arm != 'stock':
            (toolchains / version.strip().replace('/', '--').replace(':', '---')).symlink_to(lean.parent.parent / 'toolchain')
        return at / name

    def seconds(text, run, home):
        (work / 'File.lean').write_text(f'{text}\nexample : "{what} {run}" = "{what} {run}" := rfl\n')
        env = {'HOME': str(home), 'ELAN_HOME': str(user / '.elan'), 'PATH': '/usr/bin:/bin', 'TMPDIR': str(at), 'LC_ALL': 'C.UTF-8'}
        with open(at / 'said', 'w') as said:  # a file, as what a run leaves going would hold a pipe open
            start = time.perf_counter()
            status = subprocess.run([lean, 'File.lean'], cwd=work, env=env, stdin=subprocess.DEVNULL, stdout=said, stderr=said).returncode
            took = time.perf_counter() - start
        if status != 0:
            sys.exit(f'lean-file.py: {lean} exited {status}: {(at / "said").read_text()[:2000]}')
        until_alone()
        return took

    filled = new_home('filled') if what == 'warm-up' else at / 'filled'
    rounds = [statistics.mean(seconds(text, len(FILES) * r + i, new_home(f'home-{r}-{i}') if what == 'new' else filled) for i, text in enumerate(FILES))
              for r in range(1 if what == 'warm-up' else ROUNDS)]
    out.write_text(json.dumps({'rounds': rounds, 'wallSeconds': statistics.median(rounds)}) + '\n')


if __name__ == '__main__':
    match sys.argv[1:]:
        case [arm, 'warm-up' | 'filled' | 'new' as what, at, out]:
            main(arm, what, Path(at).resolve(), Path(out).resolve())
        case _:
            sys.exit('usage: lean-file.py stock|RELEASE warm-up|filled|new DIR OUT.json')
