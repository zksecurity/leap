#!/usr/bin/env python3
"""levels.py PLAN: the root package's modules in a leap build's plan (.lake/leap/plan.json), as `leap build` takes them
(+MODULE), one line per level: a module is in the line after the last one that has a module it imports, so that none of a
line imports another of it, directly or through others. The heartbeat report's synchronous pass asks for a line at a time
(mathlib-cold.sh), and every import is the normal build's."""
import json
import sys


def levels(plan):
    modules = {m['name']: [i['module'] for i in m['imports']] for m in plan['modules'] if m['package'] == plan['root']}
    level = {}
    # Each module after the ones it imports, without recursion: import chains can be longer than Python's stack.
    for name in modules:
        todo = [name]
        while todo:
            m = todo[-1]
            waiting = [i for i in modules[m] if i in modules and i not in level]
            if waiting:
                todo += waiting
            else:
                level[m] = max((level[i] + 1 for i in modules[m] if i in modules), default=0)
                todo.pop()
    out = [[] for _ in range(max(level.values(), default=-1) + 1)]
    for name in sorted(level):
        out[level[name]].append(name)
    return out


if __name__ == '__main__':
    with open(sys.argv[1]) as f:
        for names in levels(json.load(f)):
            print(*('+' + name for name in names))
