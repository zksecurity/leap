#!/usr/bin/env python3
"""Interrupt one pinned checkout while the other is still fetching."""
import fcntl
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import time


def wait_for(predicate):
    deadline = time.monotonic() + 60
    while not predicate():
        if time.monotonic() >= deadline:
            raise TimeoutError("waiting for checkout")
        time.sleep(0.02)


def git():
    if sys.argv[1] == "fetch":
        work = Path(os.environ["CHECKOUT_TEST"])
        package = Path.cwd().name
        (work / package).write_text(str(os.getpid()))
        (work / (package + ".ready")).touch()
        wait_for((work / "release").exists)
    os.execv(os.environ["REAL_GIT"], sys.argv)


def stopped(pid):
    try:
        return Path(f"/proc/{pid}/stat").read_text().split(") ")[1].startswith("Z")
    except (FileNotFoundError, ProcessLookupError):  # gone before the file is opened, or before it is read
        return True


def check(work, leap, cancel):
    (work / "git").symlink_to(Path(__file__).resolve())
    env = dict(os.environ, PATH=f"{work}:{os.environ['PATH']}", REAL_GIT=shutil.which("git"), CHECKOUT_TEST=str(work))
    with subprocess.Popen(["leap", "cache", "key"], executable=leap, env=env) as cli:
        try:
            wait_for(lambda: cli.poll() is not None or all((work / f"{pkg}.ready").exists() for pkg in ("left", "right")))
            assert cli.poll() is None
            left, right = (int((work / pkg).read_text()) for pkg in ("left", "right"))
            if cancel:
                cli.terminate()
                assert cli.wait(timeout=60) == 128 + signal.SIGTERM
                wait_for(lambda: stopped(left) and stopped(right))
            else:
                # Kill only our direct helper. Its Git child must die while
                # the surviving helper still owns its checkout under the lock.
                helper = os.getpgid(right)
                assert int(Path(f"/proc/{helper}/stat").read_text().split(") ")[1].split()[1]) == cli.pid
                assert Path(f"/proc/{helper}/exe").samefile(leap)
                os.kill(helper, signal.SIGKILL)
                wait_for(lambda: stopped(right))
                assert not stopped(left)
                fd = os.open(".", os.O_RDONLY)
                try:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    pass
                else:
                    raise AssertionError("workspace unlocked during fetch")
                finally:
                    os.close(fd)
                (work / "release").touch()
                assert cli.wait(timeout=60) == 1
        finally:
            (work / "release").touch()
            if cli.poll() is None:
                cli.terminate()


if Path(sys.argv[0]).name == "git":
    git()
else:
    for cancel in (False, True):
        with tempfile.TemporaryDirectory() as temp:
            check(Path(temp), sys.argv[1], cancel)
        shutil.rmtree(".lake")
