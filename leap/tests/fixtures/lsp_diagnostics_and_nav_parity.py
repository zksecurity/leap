"""Differential LSP test for 4.37 capabilities legend, tactic macro go-to-definition, and bad-import line."""
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

leap_bin, stock_lake, project = sys.argv[1:]
project_dir = Path(project)
main_file = project_dir / "App" / "Main.lean"
main_uri = main_file.resolve().as_uri()

VALID_SRC = """\
import Init

theorem rwTest (a b : Nat) : a + b = b + a := by
  rw [Nat.add_comm]
"""

BAD_IMPORT_SRC = """\
-- leading comment
import Init

import Nonexistent.Bogus.ModXYZ

def x := 1
"""

BAD_SUBMOD_SRC = """\
-- leading comment
import Init

import Init.NoSuchChild.GrandChild

def x := 1
"""


def pos_of(text: str, needle: str, offset: int = 0) -> dict:
    idx = text.index(needle) + offset
    prefix = text[:idx]
    line = prefix.count("\n")
    last_nl = prefix.rfind("\n")
    return {"line": line, "character": idx if last_nl < 0 else idx - last_nl - 1}


def collect(cmd: list[str], extra_env: dict[str, str] | None = None) -> dict:
    client = LspClient(cmd, project_dir, env=extra_env)
    client.start()
    try:
        init = client.initialize()
        caps = init["result"]["capabilities"]
        out = {
            "semanticTokensProvider": caps.get("semanticTokensProvider"),
            "workDoneProgress": {
                k: (caps.get(k) or {}).get("workDoneProgress")
                for k in ("codeActionProvider", "inlayHintProvider", "signatureHelpProvider", "colorProvider")
            },
        }

        client.did_open(main_uri, VALID_SRC, version=1)
        client.wait_for_diagnostics(main_uri, 1)
        rw_pos = pos_of(VALID_SRC, "rw [Nat.add_comm]", 0)
        for m in ("definition", "declaration", "typeDefinition"):
            r = client.request(f"textDocument/{m}", {"textDocument": {"uri": main_uri}, "position": rw_pos})
            assert "error" not in r, (m, r)
            locs = r.get("result") or []
            out[f"rw_{m}"] = [
                (Path(l.get("targetUri", l.get("uri", ""))).name, l.get("targetSelectionRange", l.get("range")))
                for l in locs
            ]

        client.did_change(main_uri, 2, [{"text": BAD_IMPORT_SRC}])
        client.wait_for_diagnostics(main_uri, 2)
        diags = client.diagnostics.get(main_uri)
        out["bad_import"] = [
            (d["range"], d["severity"], d["message"].splitlines()[0])
            for d in diags
        ]

        client.did_change(main_uri, 3, [{"text": BAD_SUBMOD_SRC}])
        client.wait_for_diagnostics(main_uri, 3)
        diags2 = client.diagnostics.get(main_uri)
        out["bad_submod"] = [
            (d["range"], d["severity"], d["message"].splitlines()[0])
            for d in diags2
        ]

        client.did_close(main_uri)
        assert client.shutdown_and_exit() == 0
        return out
    finally:
        client.close()


main_file.parent.mkdir(parents=True, exist_ok=True)
main_file.write_text(VALID_SRC)

stock_env = {k: v for k, v in os.environ.items() if not k.startswith("LEAP_")}
stock_res = collect([stock_lake, "serve", "--", str(project_dir)], extra_env=stock_env)
leap_res = collect([leap_bin, "serve"])

assert leap_res["semanticTokensProvider"] == stock_res["semanticTokensProvider"], (
    f"semanticTokensProvider mismatch:\nstock={stock_res['semanticTokensProvider']}\nleap={leap_res['semanticTokensProvider']}"
)
assert leap_res["workDoneProgress"] == stock_res["workDoneProgress"], (
    f"workDoneProgress mismatch:\nstock={stock_res['workDoneProgress']}\nleap={leap_res['workDoneProgress']}"
)

for m in ("rw_definition", "rw_declaration", "rw_typeDefinition"):
    assert leap_res[m] == stock_res[m], f"{m}: stock={stock_res[m]} leap={leap_res[m]}"
    assert len(leap_res[m]) > 0, f"{m} returned empty"

assert leap_res["bad_import"] == stock_res["bad_import"], (
    f"bad_import mismatch:\nstock={stock_res['bad_import']}\nleap={leap_res['bad_import']}"
)
assert leap_res["bad_import"][0][0]["start"] == {"line": 1, "character": 0}, leap_res["bad_import"]
assert leap_res["bad_import"][0][2] == "unknown module prefix 'Nonexistent'", leap_res["bad_import"]

assert len(leap_res["bad_submod"]) == len(stock_res["bad_submod"]) == 1, (
    f"bad_submod count mismatch:\nstock={stock_res['bad_submod']}\nleap={leap_res['bad_submod']}"
)
assert leap_res["bad_submod"][0][:2] == stock_res["bad_submod"][0][:2], (
    f"bad_submod range/severity mismatch:\nstock={stock_res['bad_submod']}\nleap={leap_res['bad_submod']}"
)
assert leap_res["bad_submod"][0][0]["start"] == {"line": 1, "character": 0}, leap_res["bad_submod"]
assert "of module Init.NoSuchChild.GrandChild does not exist" in leap_res["bad_submod"][0][2], leap_res["bad_submod"]
assert "of module Init.NoSuchChild.GrandChild does not exist" in stock_res["bad_submod"][0][2], stock_res["bad_submod"]
