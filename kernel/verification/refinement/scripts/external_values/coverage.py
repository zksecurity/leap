"""Inventory source-backed linked values and identify the Rust cases exercising them."""
import csv
from collections import defaultdict, deque
import json
from pathlib import Path
import re
import subprocess

from check_external_templates import GEN, MODELS, ROOT, parse_defined_names, strip_lean_comments
from external_values.classes import FIXTURE_FIELDS, OBSERVED, classes

NUMERAL_OR_LITERAL = re.compile(
    r'(?<![\w.])(?:0[xX][0-9a-fA-F_]+|0[bB][01_]+|[0-9][0-9_]*)(?:#\w+)?\b'
    r'|"(?:\\.|[^"\\])*"|(?<![\w)])#?\[(?!:)'
)
# These helpers construct or observe inputs and outputs of the named Rust comparisons.
FIXTURES = {
    "num_bigint.biguint.BigUint.Insts.CoreStrTraitsFromStrParseBigIntError.from_str": (
        "num_bigint.ParseBigIntError.debugKind",
    ),
}


def get_inventory(output):
    paths = sorted(MODELS.glob("*.lean")) + [GEN / (x + ".lean") for x in ("FunsExternal", "TypesExternal")]
    sources = {".".join(p.relative_to(p.parents[1]).with_suffix("").parts): p for p in paths}
    source = Path(__file__).with_name("Inventory.lean").read_text()
    imports = {line.removeprefix("import all ") for line in source.splitlines() if line.startswith("import all ")}
    if imports != set(sources):
        raise ValueError(f"value inventory module lists differ: {sorted(imports ^ sources.keys())}")
    path = output / "model-inventory.jsonl"
    with path.open("w") as stream:
        subprocess.run(["lake", "env", "lean", "-DmaxHeartbeats=20000", str(Path(__file__).with_name("Inventory.lean"))],
                       cwd=ROOT, stdout=stream, check=True)
    records = [json.loads(line) for line in path.read_text().splitlines()]
    inventory = {row["name"]: row for row in records}
    if not inventory or len(inventory) != len(records):
        raise ValueError("empty or duplicate linked value inventory")
    return inventory, sources, parse_defined_names(paths)


def write_coverage(output, direct, host_cases, inventory, sources, manual, nullary):
    tests = {name: {name} for name in direct}
    witnesses = defaultdict(set)
    fixture = defaultdict(set)
    for tested in sorted(tests):
        for dep in FIXTURES.get(tested, ()):
            if dep not in inventory:
                raise ValueError(f"unknown comparison fixture or observation {dep}")
            fixture[dep].add(tested)
        queue = deque([tested, *FIXTURES.get(tested, ())])
        seen = set(queue)
        while queue:
            n = queue.popleft()
            if n not in inventory:
                continue
            for dep in inventory[n]["deps"]:
                if dep in inventory and dep not in seen:
                    seen.add(dep)
                    witnesses[dep].add(tested)
                    queue.append(dep)
    missing = []
    rows = []
    stripped = {mod: strip_lean_comments(path.read_text()).splitlines() for mod, path in sources.items()}
    classed = classes()
    with (output / "linked-value-classes.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("name", "class", "evidence"))
        writer.writerows((n, c, why) for n, (c, why) in sorted(classed.items()))
    with (output / "linked-value-coverage.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("name", "source", "line", "source_kind", "literal_or_table", "comparison", "rust_probes"))
        for n, row in sorted(inventory.items()):
            module, start, end = row["module"], row["selection"], row["end"]
            source = "\n".join(stripped[module][start - 1:end])
            kind = "projection" if row["projection"] else manual.get(n, ("definition",))[0]
            if ":=" in source:
                body = source.split(":=", 1)[1]
            else:
                body = re.split(r"\n\s*\|", source, maxsplit=1)[-1]
            literal = kind != "projection" and bool(NUMERAL_OR_LITERAL.search(body))
            if n in tests:
                method, examples = "direct", tests[n]
            elif n in fixture:
                method, examples = "fixture or observation", fixture[n]
            elif witnesses[n]:
                method, examples = "dependency of compared body", witnesses[n]
            elif kind == "projection":
                method, examples = "generated field projection", set()
            elif n in classed:
                method, examples = classed[n][0], set()
            else:
                method, examples = "no differential", set()
            # A proof device's value is never compared: no trusted object depends on it (classes.py).
            if (literal or n in nullary) and not (examples or (method == "signed host row" and n in host_cases)
                                                  or method == "proof device"):
                missing.append(n)
            row = (n, sources[module].relative_to(ROOT), start, kind, literal, method, ",".join(sorted(examples)))
            rows.append(row)
            writer.writerow(row)
    print("Dependency coverage describes a reached definition and does not compare that definition on every input.")
    return missing, rows


# A row reached only through compared bodies or fixtures passes with one of these reviewed helper classes.
HELPER_PASSING = {"covered through callers", "comparison fixture"}
# The comparisons and reviewed classes a row may end with; any other final comparison fails the gate.
PASSING = {"direct", "generated field projection", "projection with every caller direct or covered",
           "field with a TypeFields observer", "field read only by comparison fixtures"} | HELPER_PASSING


def residue(rows, helper_kinds, projected, observed=frozenset(OBSERVED)):
    """Each row's final comparison, and the rows whose final comparison is neither direct nor a reviewed class."""
    passing = PASSING | {kind for kind, _ in classes().values()}
    final, left = {}, []
    for n, *_, method, _ in rows:
        if method in {"dependency of compared body", "fixture or observation"}:
            if helper_kinds.get(n) in HELPER_PASSING:
                method = helper_kinds[n]
            elif n in projected:
                method = "projection with every caller direct or covered"
            elif n in observed:
                method = "field with a TypeFields observer"
            elif n in FIXTURE_FIELDS:
                method = "field read only by comparison fixtures"
        final[n] = method
        if method not in passing:
            left.append(n)
    return final, left


def resolve(output, rows, helper_kinds, projected):
    """Rewrite linked-value-coverage.tsv with each reached row's reviewed class and return the errors: the gate passes
    exactly when every linked value is compared directly or carries a reviewed class whose premise this run checked."""
    final, left = residue(rows, helper_kinds, projected)
    errors = []
    if left:
        errors.append(f"linked values neither compared directly nor carrying a reviewed class: {', '.join(sorted(left))}")
    # Rejecting controls: a reached row stripped of its observer class, a classed row stripped of its class (as when it
    # leaves `classes.py`), and a row with a comparison the rule does not name.
    stripped = next(iter(OBSERVED))
    if stripped not in residue(rows, helper_kinds, projected - {stripped}, observed=set(OBSERVED) - {stripped})[1]:
        errors.append(f"the class rule did not reject {stripped} without its class")
    for control, method in ((sorted(classes())[0], "no differential"), ("flat.bad", "no differential"),
                            (rows[0][0], "unnamed comparison")):
        changed = [(*row[:5], method if row[0] == control else row[5], row[6]) for row in rows]
        if control not in residue(changed, helper_kinds, projected)[1]:
            errors.append(f"the class rule did not reject {control} with the comparison '{method}'")
    counts = defaultdict(int)
    with (output / "linked-value-coverage.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("name", "source", "line", "source_kind", "literal_or_table", "comparison", "rust_probes"))
        for row in rows:
            method = final[row[0]]
            counts[method] += 1
            writer.writerow((*row[:5], method, row[6]))
    print(f"{len(rows)} linked values: " + ", ".join(f"{n} {k}" for k, n in sorted(counts.items())))
    return errors
