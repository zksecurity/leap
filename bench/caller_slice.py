#!/usr/bin/env python3
"""The systemd user slice a measured scope starts in (`systemd-run --user --scope --slice="$(caller_slice.py)"`): the
caller's own, so that the slice's limits and freezes cover the scope too. A caller outside the user manager, such as a
job in a scope of the system manager, is in none of its slices: its scope starts in app.slice, systemd's default
(--slice-inherit fails for such a job: "Failed to get PID slice")."""
import re
from pathlib import Path


def caller_slice(cgroup: str) -> str:
    """The innermost slice of the user manager in CGROUP, the text of a process's /proc/PID/cgroup."""
    managed = re.search(r'/user@\d+\.service/(.*)', cgroup)
    slices = [part for part in managed[1].split('/') if part.endswith('.slice')] if managed else []
    return slices[-1] if slices else 'app.slice'


if __name__ == '__main__':
    print(caller_slice(Path('/proc/self/cgroup').read_text()))
