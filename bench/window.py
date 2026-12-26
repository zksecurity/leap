#!/usr/bin/env python3
"""window.py [--cpus SPEC] [--events LIST] OUT.json CMD... | --width SPEC: run CMD (a build, already pinned to its CPUs) and record its build window
into OUT.json: the wall time from its exec to its exit (wallSeconds), its user-mode instructions and cycles with
every process it starts (perf stat's inherited counting: workers, lanes and the kernel process included; each counter's
running and enabled time, which differ when the PMU was multiplexed) and their CPU time (task-clock: ownSeconds), the
selected CPUs' (BENCH_CPUS or --cpus, default 0-7) busy, steal (the time the hypervisor gave other guests) and idle
time over the window (/proc/stat); busy less the build's own CPU time is other processes' (foreignSeconds), and the
window's disk reads (/proc/diskstats over the whole disks:
bytes and milliseconds). Exits with CMD's status. Benchmark setup, cache preparation and cleanup belong outside it.
--width prints how many CPUs SPEC has, 8 or 16: a measured build's cores (bench_width)."""
import json, os, subprocess, sys, tempfile, time
from pathlib import Path

# What a window counts, or --events' choice of it. A processor counts six events at a time, and leap opens up to five of its own in a
# file build (validate-builds.sh, which asks for the first alone): more than six take turns, and every count is then an estimate.
EVENTS = ['instructions:u', 'cycles:u']


def parse_cpus(spec):
    cpus = set()
    for part in spec.split(','):
        part = part.strip()
        if not part:
            continue
        if '-' in part:
            lo, hi = map(int, part.split('-', 1))
            if lo < 0 or hi < lo:
                raise ValueError(f'invalid CPU range: {part}')
            cpus.update(range(lo, hi + 1))
        else:
            c = int(part)
            if c < 0:
                raise ValueError(f'invalid CPU: {part}')
            cpus.add(c)
    if not cpus:
        raise ValueError(f'empty CPU list: {spec!r}')
    return cpus


def bench_width(spec):
    """How many cores a measured build has on the CPUs SPEC names: 8 or 16, all of them this process's to use."""
    cpus = parse_cpus(spec)
    if len(cpus) not in (8, 16):
        raise SystemExit(f'BENCH_CPUS={spec} is {len(cpus)} CPUs (expected 8 or 16)')
    if missing := cpus - os.sched_getaffinity(0):
        raise SystemExit(f'BENCH_CPUS={spec}: CPUs {sorted(missing)} are not this job\'s to use')
    return len(cpus)


def cpu_ticks(cpus):
    ticks = {}
    for line in Path('/proc/stat').read_text().splitlines():
        f = line.split()
        if f[0].startswith('cpu') and f[0] != 'cpu' and int(f[0][3:]) in cpus:
            v = list(map(int, f[1:9]))
            ticks[f[0]] = (sum(v) - v[3] - v[4] - v[7], v[3] + v[4], v[7])  # busy, idle (idle and iowait), steal
    if len(ticks) != len(cpus):
        raise SystemExit(f'window.py: requested {len(cpus)} CPUs ({sorted(cpus)}), found {len(ticks)} online')
    return ticks


def disk_reads():
    disks = {p.name for p in Path('/sys/block').iterdir() if (p / 'device').exists()}
    sectors = millis = 0
    for line in Path('/proc/diskstats').read_text().splitlines():
        f = line.split()
        if f[2] in disks:
            sectors += int(f[5])
            millis += int(f[6])
    return sectors * 512, millis


def main():
    args = sys.argv[1:]
    if args[:1] == ['--width']:
        print(bench_width(args[1]))
        return
    cpus_spec = os.environ.get('BENCH_CPUS', '0-7')
    if len(args) >= 2 and args[0] == '--cpus':
        cpus_spec, args = args[1], args[2:]
    events = EVENTS
    if len(args) >= 2 and args[0] == '--events':
        events, args = args[1].split(','), args[2:]
    cpus = parse_cpus(cpus_spec)
    out, cmd = Path(args[0]), args[1:]
    hz = os.sysconf('SC_CLK_TCK')
    with tempfile.NamedTemporaryFile('r', suffix='.perf') as perf:
        ticks0, (bytes0, ms0) = cpu_ticks(cpus), disk_reads()
        start = time.monotonic_ns()
        status = subprocess.run(['perf', 'stat', '-x', ',', '-e', ','.join([*events, 'task-clock']), '-o', perf.name, '--', *cmd]).returncode
        wall = (time.monotonic_ns() - start) / 1e9
        ticks1, (bytes1, ms1) = cpu_ticks(cpus), disk_reads()
        counters, own = {}, None
        for line in perf.read().splitlines():
            f = line.split(',')
            if len(f) >= 3 and f[2] == 'task-clock':
                own = float(f[0]) / 1000
            if len(f) >= 6 and f[2] in events:
                counters[f[2]] = {'count': int(f[0]) if f[0].isdigit() else None, 'runNs': int(f[3]), 'enabledPercent': float(f[4])}
    busy = sum(ticks1[c][0] - ticks0[c][0] for c in ticks1) / hz
    idle = sum(ticks1[c][1] - ticks0[c][1] for c in ticks1) / hz
    steal = sum(ticks1[c][2] - ticks0[c][2] for c in ticks1) / hz
    out.write_text(json.dumps({'exit': status, 'wallSeconds': wall, 'counters': counters, 'ownSeconds': own,
                               'cpus': {'list': cpus_spec, 'count': len(cpus), 'busySeconds': busy, 'idleSeconds': idle,
                                        'stealSeconds': steal, 'foreignSeconds': busy - own},
                               'diskRead': {'bytes': bytes1 - bytes0, 'millis': ms1 - ms0}}) + '\n')
    sys.exit(status)


if __name__ == '__main__':
    main()
