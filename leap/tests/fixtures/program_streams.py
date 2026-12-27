"""A program that the user starts reads and writes the standard streams of its caller as it goes (#1056): `program_streams.py
COMMAND...` talks to the program of `program_streams.lean`, line by line, through pipes and through a terminal."""
import os
import pty
import select
import signal
import subprocess
import sys
import time

command = sys.argv[1:]
LIMIT = 60


def expect(fd: int, wanted: bytes) -> bytes:
    """What comes from `fd` up to `wanted`, or fail."""
    got, end = b"", time.monotonic() + LIMIT
    while wanted not in got:
        if not select.select([fd], [], [], max(0, end - time.monotonic()))[0]:
            sys.exit(f"no {wanted!r} from {command} within {LIMIT} s, only {got!r}")
        new = os.read(fd, 4096)
        if not new:
            sys.exit(f"{command} ended before {wanted!r}, after {got!r}")
        got += new
    return got


def start(*arguments: str, stdin: int) -> subprocess.Popen:
    return subprocess.Popen(command + list(arguments), stdin=stdin, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)


def end_group(program: subprocess.Popen) -> None:
    """End what is left of the program and of what it started."""
    try:
        os.killpg(program.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass


# Each line's reply comes before the next line is sent. The two outputs stay apart, and the exit status is the program's.
program = start(stdin=subprocess.PIPE)
try:
    out, err = b"", expect(program.stderr.fileno(), b"ready\n")
    for line in (b"one", b"two"):
        program.stdin.write(line + b"\n")
        program.stdin.flush()
        out += expect(program.stdout.fileno(), b"echo: " + line + b"\n")
    # The program leaves a `sleep 100` behind, which has none of its streams: they end with the program.
    more_out, more_err = program.communicate(timeout=LIMIT)
finally:
    end_group(program)
if (out + more_out, err + more_err, program.returncode) != (b"echo: one\necho: two\nbye\n", b"ready\n", 3):
    sys.exit(f"{command}: {out + more_out!r}, {err + more_err!r}, exit {program.returncode}")

# A high status is the program's own, not a signal's. What the program starts has the three standard descriptors alone.
for argument, codes, out in [("200", [200], b"bye\n"), ("killed", [-signal.SIGKILL, 128 + signal.SIGKILL], b""), ("descriptors", [3], b"0\n1\n2\nbye\n")]:
    program = start(argument, stdin=subprocess.DEVNULL)
    try:
        done = program.communicate(timeout=LIMIT)
    finally:
        end_group(program)
    if program.returncode not in codes or done != (out, b"ready\n"):
        sys.exit(f"{command} {argument}: {done[0]!r}, {done[1]!r}, exit {program.returncode}")

# In a terminal, where a program outside the foreground's process group would be stopped as it reads.
pid, terminal = pty.fork()
if pid == 0:
    # A job in the background has the interrupt ignored, and the programs it starts too.
    signal.signal(signal.SIGINT, signal.SIG_DFL)
    os.execvp(command[0], command)
expect(terminal, b"ready\r\n")
os.write(terminal, b"three\n")
expect(terminal, b"echo: three\r\n")
# The terminal's interrupt ends it.
os.write(terminal, b"\x03")
end = time.monotonic() + LIMIT
while (done := os.waitpid(pid, os.WNOHANG))[0] == 0:
    if time.monotonic() > end:
        os.killpg(pid, signal.SIGKILL)
        sys.exit(f"{command} goes on after an interrupt")
    time.sleep(0.05)
if done[1] == 0:
    sys.exit(f"{command} ended well on an interrupt")
