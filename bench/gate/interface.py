"""interface.py LEAP_ELAB STOCK HOME OWN OWN_HOME: whether importers see the same of each module in the workspace STOCK, whose modules leap took from
stock's .olean files, as in OWN, the same sources built by leap; HOME and OWN_HOME are the homes of the two builds, whose caches have the artifacts.
Prints a line of JSON for each module that differs (`leap-elab artifact-interface`), then a summary; exit status 1 if one does."""
import json, subprocess, sys
from pathlib import Path


def artifacts(root, home):
    rows = map(json.loads, (root / ".lake/leap/build/status.jsonl").read_text().splitlines())
    places = [home / ".cache/leap/artifacts", root / ".lake/leap/build/artifacts"]
    return {r["module"]: next(p for d in places if (p := d / f"{r['artifact']}.oleap").exists()) for r in rows if r.get("artifact")}


leap, stock, home, own, own_home = map(Path, sys.argv[1:])
old, new = artifacts(stock, home), artifacts(own, own_home)
pairs = [(old[m], new[m]) for m in old if m in new]
run = subprocess.run([leap, "artifact-interface"], input="".join(f"{a} {b}\n" for a, b in pairs), stdout=subprocess.PIPE, text=True, check=True)
rows = [json.loads(line) for line in run.stdout.splitlines()]
differ = [r for r in rows if not r["same"]]
for r in differ:
    print(json.dumps(r))
print(f"{len(differ)} of {len(rows)} modules look different to importers" + (": " + ", ".join(r["module"] for r in differ[:8]) if differ else ""))
sys.exit(bool(differ) or len(rows) != len(old))
