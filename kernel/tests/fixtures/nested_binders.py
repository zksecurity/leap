"""Lean 4.38 nested keys that differ only by binder annotations (#1775)."""
import json
from pathlib import Path
import tempfile

from exporter import invoke
from small import Ndjson


def generate(tests: Path):
    source = Path(__file__).resolve().parents[1] / "lean-deviations/NestedBinders.lean"
    with tempfile.TemporaryDirectory() as work:
        (Path(work) / source.name).write_bytes(source.read_bytes())
        invoke("lean", ["-o", source.stem + ".olean", source.name], work)
        control = tests / "nested-Same.ndjson"
        control.write_bytes(invoke("leanexport", [source.stem, "--", "Same.rec_1"], work))
        invoke("leanchecker", ["--from-export", control.resolve()], work)
        for root, name, info in (("W₂", "_y", "implicit"), ("Names", "_y", "default"),
                                 ("Flags", "_x", "implicit")):
            data = invoke("leanexport", [source.stem, "--", root + ".rec_2"], work)
            stream = Ndjson.from_bytes(data)
            block = json.loads(stream.lines.pop())
            ind = block["inductive"]
            first, second = ind["ctors"]
            assert ind["types"][0]["name"] == stream.names[root]
            assert ind["types"][0]["numNested"] == 2
            assert len(ind["recs"]) == 3 and ind["recs"][0]["numMotives"] == 3

            # Lean 4.38's exporter shares both constructor types via Expr.eqv.
            # Restore just the second List element's binder before stock replay.
            assert first["type"] == second["type"]
            nodes = {o["ie"]: o for o in map(json.loads, stream.lines) if "ie" in o}
            ctor = nodes[first["type"]]["forallE"]
            field = nodes[ctor["type"]]["app"]
            pi = nodes[field["arg"]]["forallE"]
            assert pi["name"] == stream.names["_x"] and pi["binderInfo"] == "default"
            arg = stream.expr(forallE={**pi, "name": stream.name(name), "binderInfo": info})
            domain = stream.expr(app={**field, "arg": arg})
            second["type"] = stream.expr(forallE={**ctor, "type": domain})
            stream.emit(block)
            path = tests / f"nested-{root}.ndjson"
            path.write_bytes(stream.to_bytes())
            invoke("leanchecker", ["--from-export", path.resolve()], work)
