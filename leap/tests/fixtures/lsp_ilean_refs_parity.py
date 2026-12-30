"""Differential LSP test for unopened-module `.ilean` references, rename, workspace/symbol, and callHierarchy."""
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

leap_bin, stock_lake, project = sys.argv[1:]
project_dir = Path(project)
dep_file = project_dir / "App" / "Dep.lean"
main_file = project_dir / "App" / "Main.lean"
main_uri = main_file.resolve().as_uri()
dep_uri = dep_file.resolve().as_uri()

DEP_SRC = """\
import Init

namespace IleanTest
def unopenedHelperVal (n : Nat) : Nat := n + 10
def unopenedCaller (n : Nat) : Nat := unopenedHelperVal n + 1
end IleanTest
"""

MAIN_SRC = """\
import App.Dep

structure MainBox where
  val : Nat

def mainCaller (n : Nat) : Nat := IleanTest.unopenedHelperVal n
"""


def pos_of(text: str, needle: str, offset: int = 0) -> dict:
    idx = text.index(needle) + offset
    prefix = text[:idx]
    line = prefix.count("\n")
    last_nl = prefix.rfind("\n")
    return {"line": line, "character": idx if last_nl < 0 else idx - last_nl - 1}


def sort_locs(val):
    return sorted(
        [(x["uri"], x["range"]["start"]["line"], x["range"]["start"]["character"],
          x["range"]["end"]["line"], x["range"]["end"]["character"]) for x in (val or [])]
    )


def norm_rename(val):
    changes = (val or {}).get("changes") or {}
    return {
        u: sorted([(e["range"]["start"]["line"], e["range"]["start"]["character"],
                    e["range"]["end"]["line"], e["range"]["end"]["character"], e["newText"]) for e in edits])
        for u, edits in changes.items()
    }


def collect(cmd: list[str], extra_env: dict[str, str] | None = None) -> dict:
    client = LspClient(cmd, project_dir, env=extra_env)
    client.start()
    try:
        client.initialize()
        # Open ONLY `App/Main.lean`; leave `App/Dep.lean` unopened!
        client.did_open(main_uri, MAIN_SRC, version=1)
        client.wait_for_diagnostics(main_uri, 1)
        client.request("$/lean/waitForILeans", {"uri": main_uri, "version": 1})

        out = {}
        # 1. workspace/symbol finds symbol in unopened `App/Dep.lean`.
        ws = client.request("workspace/symbol", {"query": "unopenedCaller"})
        assert "error" not in ws, ws
        out["ws_sym"] = [
            (s["name"], s["location"]["uri"], s["location"]["range"])
            for s in (ws.get("result") or [])
            if "unopenedCaller" in s["name"]
        ]

        # 2. Cross-file references & rename on `unopenedHelperVal` from `Main.lean` include unopened `Dep.lean`!
        pos = pos_of(MAIN_SRC, "unopenedHelperVal", 2)
        refs = client.request(
            "textDocument/references",
            {"textDocument": {"uri": main_uri}, "position": pos, "context": {"includeDeclaration": True}},
        )
        assert "error" not in refs, refs
        out["refs"] = sort_locs(refs.get("result"))

        rn = client.request(
            "textDocument/rename",
            {"textDocument": {"uri": main_uri}, "position": pos, "newName": "renamedHelperVal"},
        )
        assert "error" not in rn, rn
        out["rename"] = norm_rename(rn.get("result"))

        # 3. Call hierarchy on `unopenedHelperVal` (defined in unopened `Dep.lean`) and outgoing from `mainCaller`.
        ch = client.request(
            "textDocument/prepareCallHierarchy",
            {"textDocument": {"uri": main_uri}, "position": pos},
        )
        assert "error" not in ch, ch
        items = ch.get("result") or []
        out["ch_prepare"] = [(it["name"], it["uri"], it["range"]) for it in items]
        if items:
            inc = client.request("callHierarchy/incomingCalls", {"item": items[0]})
            assert "error" not in inc, inc
            out["ch_incoming"] = sorted(
                (c["from"]["name"], c["from"]["uri"], len(c["fromRanges"]))
                for c in (inc.get("result") or [])
            )

        main_pos = pos_of(MAIN_SRC, "mainCaller", 2)
        ch_main = client.request(
            "textDocument/prepareCallHierarchy",
            {"textDocument": {"uri": main_uri}, "position": main_pos},
        )
        assert "error" not in ch_main, ch_main
        main_items = ch_main.get("result") or []
        if main_items:
            outg = client.request("callHierarchy/outgoingCalls", {"item": main_items[0]})
            assert "error" not in outg, outg
            out["ch_outgoing"] = sorted(
                (c["to"]["name"], c["to"]["uri"], len(c["fromRanges"]))
                for c in (outg.get("result") or [])
            )

        # 4. Call hierarchy outgoingCalls on a structure includes field type references (`Nat`).
        box_pos = pos_of(MAIN_SRC, "MainBox", 2)
        ch_box = client.request(
            "textDocument/prepareCallHierarchy",
            {"textDocument": {"uri": main_uri}, "position": box_pos},
        )
        assert "error" not in ch_box, ch_box
        box_items = ch_box.get("result") or []
        if box_items:
            outg_box = client.request("callHierarchy/outgoingCalls", {"item": box_items[0]})
            assert "error" not in outg_box, outg_box
            out["ch_box_outgoing"] = sorted(
                (c["to"]["name"], c["to"]["uri"], len(c["fromRanges"]))
                for c in (outg_box.get("result") or [])
            )

        # 5. Watching `.ilean` deletion removes the references that it gave; re-creating restores them. leap has those of its own
        # build of the module, which stay.
        dep_ilean = project_dir / ".lake" / "build" / "lib" / "lean" / "App" / "Dep.ilean"
        dep_ilean_uri = dep_ilean.resolve().as_uri()
        saved_ilean = dep_ilean.read_bytes()
        try:
            dep_ilean.unlink()
            client.notify(
                "workspace/didChangeWatchedFiles",
                {"changes": [{"uri": dep_ilean_uri, "type": 3}]},
            )
            ws_del = client.request("workspace/symbol", {"query": "unopenedCaller"})
            assert "error" not in ws_del, ws_del
            out["ws_after_delete"] = [
                s["name"] for s in (ws_del.get("result") or []) if "unopenedCaller" in s["name"]
            ]

            dep_ilean.write_bytes(saved_ilean)
            client.notify(
                "workspace/didChangeWatchedFiles",
                {"changes": [{"uri": dep_ilean_uri, "type": 1}]},
            )
            ws_readd = client.request("workspace/symbol", {"query": "unopenedCaller"})
            assert "error" not in ws_readd, ws_readd
            out["ws_after_recreate"] = [
                s["name"] for s in (ws_readd.get("result") or []) if "unopenedCaller" in s["name"]
            ]
        finally:
            if not dep_ilean.exists():
                dep_ilean.write_bytes(saved_ilean)

        client.did_close(main_uri)
        assert client.shutdown_and_exit() == 0
        return out
    finally:
        client.close()


stock_env = {k: v for k, v in os.environ.items() if not k.startswith("LEAP_")}
stock_res = collect([stock_lake, "serve", "--", str(project_dir)], extra_env=stock_env)
leap_res = collect([leap_bin, "serve"])

for key in (
    "ws_sym",
    "refs",
    "rename",
    "ch_prepare",
    "ch_incoming",
    "ch_outgoing",
    "ch_box_outgoing",
    "ws_after_recreate",
):
    assert leap_res[key] == stock_res[key], (
        f"{key} mismatch:\nstock={stock_res[key]}\nleap={leap_res[key]}"
    )

assert len(leap_res["ws_sym"]) == 1 and leap_res["ws_sym"][0][1] == dep_uri
assert dep_uri in leap_res["rename"] and main_uri in leap_res["rename"]
assert len(leap_res["refs"]) == 3  # def in Dep, call in Dep, call in Main
assert any(u == dep_uri for _, u, _ in leap_res["ch_incoming"])
assert any(u == dep_uri for _, u, _ in leap_res["ch_outgoing"])
assert any(name == "Nat" for name, _, _ in leap_res["ch_box_outgoing"])
assert stock_res["ws_after_delete"] == []
assert leap_res["ws_after_delete"] == leap_res["ws_after_recreate"], leap_res["ws_after_delete"]
assert leap_res["ws_after_recreate"] == ["IleanTest.unopenedCaller"]
