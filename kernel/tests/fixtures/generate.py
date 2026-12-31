"""Generate fixtures once per set of inputs. Publish only complete directories."""
import hashlib
from pathlib import Path
import tempfile

from exporter import PIN, export, run_lean

KERNEL = Path(__file__).resolve().parents[2]
CACHE = KERNEL / "target" / "fixtures"


def generate(root: Path):
    import nested_binders
    import small
    import verification

    # Native authorization checks the equation schemas of every binary operation.
    operations = "add sub mul pow div mod gcd beq ble land lor xor shiftLeft shiftRight"
    tests = root / "tests"
    tests.mkdir()
    (tests / "nat-init.ndjson").write_bytes(
        export("Init", ["Nat." + op for op in operations.split()])
    )
    slices = tests / "slices"
    slices.mkdir()
    for module, name in (("Trace", "trace_chain"), ("Borrow", "borrow_eq_one_iff"),
                         ("Enumeration", "resolve_max_zero"), ("Probe", "probeAfterMiss"),
                         ("Probe", "probeRepeatedHead"), ("Tail", "tailEq"),
                         ("ByteLiteral", "rawBytes"),
                         ("Wrapper", "recursiveWrapper"), ("Wrapper", "cheapWrapper")):
        source = KERNEL / "tests" / "slices" / (module + ".lean")
        (slices / (name + ".ndjson")).write_bytes(export(source, [name]))
    gate = KERNEL / "tests" / "lean-deviations" / "Gate.lean"
    # The kernel rejects gateWitness : GateP, so export the valid dependencies
    # and submit that final theorem to the checker as a negative example.
    stream = small.Ndjson.from_bytes(export(gate, ["Issue.GateP", "Issue.gateWitness"]))
    name = stream.name("Issue.gateT")
    ty = stream.expr(const={"name": stream.names["Issue.GateP"], "us": []})
    value = stream.expr(const={"name": stream.names["Issue.gateWitness"], "us": []})
    stream.emit({"thm": {"name": name, "levelParams": [], "type": ty, "value": value, "all": [name]}})
    (tests / "opaque-theorem-major.ndjson").write_bytes(stream.to_bytes())
    nat_alias = KERNEL / "tests" / "lean-deviations" / "NatAlias.lean"
    (tests / "nat-alias-conversion.ndjson").write_bytes(export(nat_alias, ["t"]))
    nat_big_alias = KERNEL / "tests" / "lean-deviations" / "NatBigAlias.lean"
    (tests / "nat-big-alias-conversion.ndjson").write_bytes(
        export(nat_big_alias, ["t"], env={"LEAN_NAT_MAX_SIZE": "268435456"})
    )
    literals = KERNEL / "tests" / "lean-deviations" / "LiteralNames.lean"
    for case in ("fake-legacy-string", "fake-size", "fake-get"):
        (tests / (case + ".ndjson")).write_bytes(run_lean(literals, [case], tests))
    nested_binders.generate(tests)
    small.generate(root)
    verification.generate(root)


def cache():
    digest = hashlib.sha256()
    repo = KERNEL.parent
    inputs = [PIN, *(KERNEL / "tests").rglob("*.lean"), *(KERNEL / "tests/fixtures").glob("*.py")]
    for path in sorted(inputs):
        digest.update(str(path.relative_to(repo)).encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return CACHE / digest.hexdigest()


def fixtures():
    destination = cache()
    if not destination.exists():
        CACHE.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=CACHE) as tmp:
            root = Path(tmp) / "inputs"
            root.mkdir()
            generate(root)
            try:
                root.rename(destination)
            except OSError:
                if not destination.is_dir():
                    raise
    return destination


if __name__ == "__main__":
    print(fixtures())
