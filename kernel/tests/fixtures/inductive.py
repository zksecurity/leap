"""One exact stock replay per root so an earlier refusal cannot hide a later one."""
import json
from pathlib import Path
import subprocess
import tempfile

from exporter import invoke
from small import Ndjson

TESTS = Path(__file__).resolve().parents[1]
# Include the generated recursor, its rules and metadata even for empty types.
ROOTS = {
    "slices/PositiveProjection.lean": [
        "Always.rec", "Reach.rec", "reach_induction", "B.rec", "C.rec", "Nested.rec",
    ],
    "lean-deviations/PositiveMatch.lean": ["D.rec"],
    "lean-deviations/InductiveHeads.lean": [
        "HiddenIndex.rec", "PairIndex.rec", "HidP.rec", "queuedEta", "HasEta.rec",
        "RecBool.rec", "Erase.rec", "RecK.rec", "RecDataEta.rec", "QuotientStep.rec",
        "BetaIndex.rec", "IotaKeep.rec", "QFormer.rec", "EtaFormer.rec", "KFormer.rec",
    ],
}


def replay(path: Path, accepts: bool):
    try:
        invoke("leanchecker", ["--from-export", path.resolve()], path.parent)
    except subprocess.CalledProcessError as e:
        if accepts or e.returncode != 1 or b"Lean default kernel rejects the solution" not in e.output:
            raise RuntimeError(f"stock replay of {path.name}: {e.output.decode(errors='replace')}") from e
    else:
        if not accepts:
            raise RuntimeError(f"stock accepted malformed {path.name}")


def _projection_controls(tests: Path) -> None:
    """Tamper with a field exposed by an instance projection after stock replay."""
    data = (tests / "inductive/Reach.rec.ndjson").read_bytes()
    for case in ("missing-ih", "wrong-family", "nonrecursive"):
        b = Ndjson.from_bytes(data)
        block = json.loads(b.lines.pop())
        ind = block["inductive"]
        if case == "missing-ih":
            # The last argument of the step minor is its IH. Remove only that
            # application, keeping the rule's original telescope.
            rule = ind["recs"][0]["rules"][1]
            exprs = {obj["ie"]: obj for obj in map(json.loads, b.lines) if "ie" in obj}
            binders = []
            rhs = rule["rhs"]
            while "lam" in exprs[rhs]:
                binder = exprs[rhs]["lam"]
                binders.append(binder)
                rhs = binder["body"]
            rhs = exprs[rhs]["app"]["fn"]
            for binder in reversed(binders):
                rhs = b.expr(lam={**binder, "body": rhs})
            rule["rhs"] = rhs
        elif case == "wrong-family":
            ind["ctors"][1]["induct"] = b.names["HasSubset"]
        else:
            assert ind["types"][0]["isRec"]
            ind["types"][0]["isRec"] = False
        b.emit(block)
        # Stock replay reconstructs isRec. Leap also compares the supplied bit.
        folder = tests / ("inductive" if case == "nonrecursive" else "malformed-input")
        folder.mkdir(exist_ok=True)
        path = folder / f"reach-{case}.ndjson"
        path.write_bytes(b.to_bytes())
        replay(path, case == "nonrecursive")


def generate(tests):
    folder = tests / "inductive"
    folder.mkdir()
    for source, roots in ROOTS.items():
        with tempfile.TemporaryDirectory() as work:
            src = TESTS / source
            (Path(work) / src.name).write_bytes(src.read_bytes())
            invoke("lean", ["-o", src.stem + ".olean", src.name], work)
            for root in roots:
                path = folder / (root + ".ndjson")
                path.write_bytes(invoke("leanexport", [src.stem, "--", root], work))
                replay(path, True)
    _projection_controls(tests)
