#!/usr/bin/env python3
"""limited.py SECONDS REPORT CMD...: runs CMD, whose output goes where this script's goes, and exits as it does. When CMD isn't done after
SECONDS, all processes it started are ended, the exit status is 124, and the file REPORT, which only this makes, says what each of them
was doing: the threads with their states and stacks, what they wait for, and how much the processes compute and read from the disk
meanwhile. Linux only.

It needs no debugger, and starts no program but CMD. A thread's stack is read from the process's memory, which a process may do with those
below it: the words of the stack that follow a call instruction, by the names that the program files have for their functions, as they are
there (`c++filt` makes them readable). A few can be left over from calls that have returned. The report has
what can be read: a process that isn't dumpable, for one, shows no files and no stacks. It is limited in time and size, and whatever
goes wrong with it, the processes are ended and the exit status is 124."""
import bisect
import ctypes
import os
import platform
import re
import signal
import struct
import subprocess
import sys
import threading
import time
from pathlib import Path

PROC = Path('/proc')
REPORTING, ENDING = 60, 20  # seconds: for the report, and to end the processes
SIZE = 400_000  # characters of the report
FRAMES = 30  # of a thread
STACK = 1 << 18  # bytes of a stack that are looked at
X86 = platform.machine() == 'x86_64'
# The calls that say what a thread waits for, by whether the first argument is a file.
CALLS = {0: ('read', True), 1: ('write', True), 7: ('poll', False), 61: ('wait4', False), 72: ('fcntl', True), 73: ('flock', True), 74: ('fsync', True),
         202: ('futex', False), 230: ('clock_nanosleep', False), 232: ('epoll_wait', True), 247: ('waitid', False), 271: ('ppoll', False)} if X86 else {}


def text(path):
    try:
        return path.read_text(errors='replace')
    except OSError:
        return ''


def link(path):
    try:
        return os.readlink(path)
    except OSError:
        return '?'


def below(pid):
    """The processes below `pid`, by process number. An orphan is below this one, which takes it on (`PR_SET_CHILD_SUBREAPER`)."""
    children = {}
    for p in PROC.iterdir():
        if p.name.isdigit():
            stat = text(p / 'stat').rpartition(')')[2].split()
            if len(stat) > 1:
                children.setdefault(int(stat[1]), []).append(int(p.name))
    found, todo = [], [pid]
    while todo:
        new = children.pop(todo.pop(), [])
        found += new
        todo += new
    return [PROC / str(pid) for pid in sorted(found)]


def usage(p):
    """What `p` has used: seconds computed, pages it waited for the disk for, bytes read from the disk."""
    stat = text(p / 'stat').rpartition(')')[2].split()
    if len(stat) < 13:
        return None
    read = re.search(r'^read_bytes: (\d+)', text(p / 'io'), re.M)
    return (int(stat[11]) + int(stat[12])) / os.sysconf('SC_CLK_TCK'), int(stat[9]), int(read[1]) if read else 0


def functions(file):
    """The functions that the 64-bit ELF file `file` names, each its address and its name's place, in order, and the names."""
    with open(file, 'rb') as f:
        head = f.read(64)
        if head[:6] != b'\x7fELF\x02\x01':
            return [], b''
        f.seek(struct.unpack_from('<Q', head, 40)[0])
        size, count = struct.unpack_from('<HH', head, 58)
        sections = [struct.unpack_from('<IIQQQQII', f.read(size)) for _ in range(count)]
        for kind in (2, 11):  # SHT_SYMTAB, else SHT_DYNSYM
            for section in sections:
                if section[1] == kind:
                    f.seek(section[4])
                    symbols = f.read(section[5])
                    names = sections[section[6]]
                    f.seek(names[4])
                    # Of a defined symbol that is a function (STT_FUNC, STT_GNU_IFUNC).
                    rows = sorted((at, name) for name, info, _, where, at, _ in struct.iter_unpack('<IBBHQQ', symbols[:len(symbols) // 24 * 24])
                                  if where and info & 15 in (2, 10))
                    if rows:
                        return rows, f.read(names[5])
    return [], b''


class Symbols:
    """The functions of the files that the processes have mapped, by address."""

    def __init__(self):
        self.files = {}

    def name(self, file, at):
        if file not in self.files:
            try:
                self.files[file] = functions(file)
            except (OSError, struct.error, IndexError):
                self.files[file] = [], b''
        rows, names = self.files[file]
        i = bisect.bisect_right(rows, (at, 1 << 32)) - 1
        if i < 0:
            return hex(at)
        begin = rows[i][1]
        return names[begin:names.index(b'\0', begin)].decode(errors='replace')[:400]


def follows_call(code):
    """Whether the 7 bytes `code` end in a call instruction (x86-64)."""
    return code[2] == 0xe8 or any(code[7 - n] == 0xff and code[8 - n] >> 3 & 7 == 2 for n in range(2, 8))


class Memory:
    """A process's memory, and which of it is code."""

    def __init__(self, p):
        self.file = open(p / 'mem', 'rb', 0)
        self.maps, bases = [], {}
        for line in text(p / 'maps').splitlines():
            span, kind, offset, _, _, *name = line.split(None, 5)
            start, end = (int(x, 16) for x in span.split('-'))
            name = name[0] if name else ''
            if int(offset, 16) == 0:
                bases.setdefault(name, start)
            self.maps.append((start, end, kind, name))
        self.code = [(start, end, name, bases[name]) for start, end, kind, name in self.maps if 'x' in kind and name.startswith('/') and name in bases]

    def read(self, at, n):
        try:
            self.file.seek(at)
            return self.file.read(n)
        except (OSError, ValueError, OverflowError):
            return b''

    def function(self, at, symbols, is_return):
        for start, end, name, base in self.code:
            if start <= at < end:
                if is_return and X86:
                    code = self.read(at - 7, 7)
                    if len(code) < 7 or not follows_call(code):
                        return None
                return f"{symbols.name(name, at - base - is_return)}  [{os.path.basename(name)}]"
        return None

    def stack(self, sp, pc, symbols):
        frames = [self.function(pc, symbols, False) or hex(pc)]
        end = next((end for start, end, _, _ in self.maps if start <= sp < end), sp)
        words = self.read(sp, min(STACK, end - sp))
        for (word,) in struct.iter_unpack('<Q', words[:len(words) // 8 * 8]):
            name = self.function(word, symbols, True)
            if name and name != frames[-1]:
                frames.append(name)
                if len(frames) == FRAMES:
                    break
        return frames


def waits_for(p, t, memory):
    """What thread `t` of process `p` does, as far as that can be read."""
    call = text(t / 'syscall').split()
    state = ''.join(text(t / 'stat').rpartition(')')[2].split()[:1]) or 'ended'
    what = call[0] if call else 'its call is not readable'
    if len(call) == 9:
        nr, args = int(call[0]), [int(a, 16) for a in call[1:7]]
        name, has_file = CALLS.get(nr, (f'call {nr}', False))
        what = name + (f" of {args[0]}: {link(p / 'fd' / str(args[0]))}" if has_file else '')
        if name in ('poll', 'ppoll') and memory:
            polled = memory.read(args[0], min(args[1], 16) * 8)
            fds = struct.unpack(f'<{len(polled) // 4}i', polled[:len(polled) // 4 * 4])[::2]
            what += ' of ' + ', '.join(f"{fd}: {link(p / 'fd' / str(fd))}" for fd in fds)
        elif name == 'futex':
            what += f' {hex(args[0])}'
        elif name in ('wait4', 'waitid'):
            what += f' {ctypes.c_int(args[0]).value}'
    return f"  thread {t.name} {text(t / 'comm').strip()}: {state}, {what}, in the kernel at {text(t / 'wchan') or '-'}"


class Report:
    """The file at `path`, of at most `SIZE` characters."""

    def __init__(self, path):
        self.file = open(path, 'w', errors='replace')
        self.left = SIZE

    def say(self, line):
        if self.left <= 0:
            return
        line = line[:1000] + '\n'
        self.left -= len(line)
        self.file.write(line if self.left > 0 else '(the report is cut off here)\n')
        self.file.flush()

    def part(self, of, *args):
        """Say each line of `of(*args)`; a process that ends meanwhile, or anything else, ends this part alone."""
        try:
            for line in of(*args):
                self.say(line)
        except Exception as e:
            self.say(f'  (nothing more here: {type(e).__name__}: {e})')


def machine():
    for name in ('loadavg', 'pressure/cpu', 'pressure/io', 'pressure/memory'):
        yield f"{name}: {' | '.join(text(PROC / name).splitlines())}"
    yield ' '.join(re.findall(r'^(?:MemAvailable|Dirty|Writeback):.*', text(PROC / 'meminfo'), re.M))


def process(p, was):
    parent = (text(p / 'stat').rpartition(')')[2].split() + ['?', '?'])[1]
    yield f"\nprocess {p.name}, child of {parent}: {text(p / 'cmdline').replace(chr(0), ' ')[:300] or text(p / 'comm').strip()}"
    if now := usage(p):
        yield (f'  {now[0]:.2f} s computed, {now[1]} page faults from the disk, {now[2] >> 20} MB read' +
               (f'; in the last 2 s {now[0] - was[0]:.2f} s, {now[1] - was[1]}, {(now[2] - was[2]) >> 10} KB' if was else ''))
    try:
        memory = Memory(p)
    except OSError as e:
        memory = None
        yield f'  no stacks: {e}'
    for t in sorted((p / 'task').iterdir(), key=lambda t: int(t.name)):
        yield waits_for(p, t, memory)
    for fd in sorted((p / 'fd').iterdir(), key=lambda fd: int(fd.name)):
        locks = re.findall(r'^lock:\s*(.*)$', text(p / 'fdinfo' / fd.name), re.M)
        if locks or link(fd).startswith(('pipe:', 'socket:')):
            yield f"  file {fd.name}: {link(fd)}{''.join(' LOCK ' + lock for lock in locks)}"


def stacks(p, symbols):
    memory = Memory(p)
    yield f'\nstacks of process {p.name}'
    for t in sorted((p / 'task').iterdir(), key=lambda t: int(t.name)):
        call = text(t / 'syscall').split()
        if len(call) in (3, 9):
            yield f"  thread {t.name} {text(t / 'comm').strip()}"
            for frame in memory.stack(int(call[-2], 16), int(call[-1], 16), symbols):
                yield f'      {frame}'


def lock_waiters():
    yield '\nwaiting for locks:'
    yield from [f'  {line}' for line in text(PROC / 'locks').splitlines() if '->' in line] or ['  nobody']


def report(out):
    out.part(machine)
    before = {}
    for p in below(os.getpid()):
        try:
            before[p] = usage(p)
        except Exception:  # its part below says so, if it still fails then
            pass
    time.sleep(2)
    found = below(os.getpid())
    for p in found:
        out.part(process, p, before.get(p))
    out.part(lock_waiters)
    symbols = Symbols()
    for p in found:
        out.part(stacks, p, symbols)


def end_all():
    """End what is below this process. Only its own children are ended, which keep their numbers until they are waited for, and that happens
    nowhere else; then theirs are its children."""
    until = time.monotonic() + ENDING
    while time.monotonic() < until:
        for thread in PROC.glob('self/task/*/children'):
            for pid in text(thread).split():
                try:
                    os.kill(int(pid), signal.SIGKILL)
                except ProcessLookupError:
                    pass
        try:
            while os.waitpid(-1, os.WNOHANG)[0]:
                pass
        except ChildProcessError:
            return
        time.sleep(0.02)


def main():
    seconds, path, command = float(sys.argv[1]), sys.argv[2], sys.argv[3:]
    if ctypes.CDLL(None, use_errno=True).prctl(36, 1, 0, 0, 0) != 0:  # PR_SET_CHILD_SUBREAPER
        raise OSError(ctypes.get_errno(), 'prctl(PR_SET_CHILD_SUBREAPER)')
    child = subprocess.Popen(command)
    try:
        code = child.wait(seconds)
        sys.exit(code if code >= 0 else 128 - code)
    except subprocess.TimeoutExpired:
        pass
    try:
        out = Report(path)
        out.say(f'not done after {seconds:g} s')
        # In a thread, as the kernel can hold a reader of a process that is stuck.
        reporter = threading.Thread(target=report, args=(out,), daemon=True)
        reporter.start()
        reporter.join(REPORTING)
    except Exception as e:
        print(f'limited.py: no whole report: {type(e).__name__}: {e}', file=sys.stderr, flush=True)
    finally:
        try:
            end_all()
        finally:
            os._exit(124)


if __name__ == '__main__':
    main()
