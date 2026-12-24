"""Differential LSP test for linter `Try this:` and `UnknownIdentifier` code actions."""
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

leap_bin, stock_lake, project = sys.argv[1:]
project_dir = Path(project)
main_file = project_dir / "App" / "Main.lean"
main_uri = main_file.resolve().as_uri()

SRC = """\
import Init

namespace ActionNs
def myUniqueHelperFn (n : Nat) : Nat := n + 1
end ActionNs

def withUnusedVar (unusedParam : Nat) : Nat := 1

def withUnknownIdent : Nat := myUniqueHelperFn 3
"""


def range_of(text: str, needle: str) -> dict:
    idx = text.index(needle)
    end = idx + len(needle)
    def to_pos(i: int) -> dict:
        prefix = text[:i]
        line = prefix.count("\n")
        last_nl = prefix.rfind("\n")
        return {"line": line, "character": i if last_nl < 0 else i - last_nl - 1}
    return {"start": to_pos(idx), "end": to_pos(end)}


def resolve_actions(client: LspClient, rng: dict) -> list[tuple[str, dict | None]]:
    resp = client.request(
        "textDocument/codeAction",
        {
            "textDocument": {"uri": main_uri},
            "range": rng,
            "context": {"diagnostics": []},
        },
    )
    assert "error" not in resp, resp
    out = []
    for act in resp.get("result") or []:
        if act.get("edit") is None and act.get("data") is not None:
            r = client.request("codeAction/resolve", act)
            assert "error" not in r, r
            act = r["result"]
        out.append((act.get("title", ""), act.get("edit")))
    out.sort(key=lambda x: x[0])
    return out


def collect(cmd: list[str], extra_env: dict[str, str] | None = None) -> dict:
    client = LspClient(cmd, project_dir, env=extra_env)
    client.start()
    try:
        client.initialize()
        client.did_open(main_uri, SRC, version=1)
        client.wait_for_diagnostics(main_uri, 1)
        out = {
            "unused_var": resolve_actions(client, range_of(SRC, "unusedParam")),
            "unknown_ident": resolve_actions(client, range_of(SRC, "myUniqueHelperFn 3")),
        }
        client.did_close(main_uri)
        assert client.shutdown_and_exit() == 0
        return out
    finally:
        client.close()


main_file.parent.mkdir(parents=True, exist_ok=True)
main_file.write_text(SRC)

stock_env = {k: v for k, v in os.environ.items() if not k.startswith("LEAP_")}
stock_res = collect([stock_lake, "serve", "--", str(project_dir)], extra_env=stock_env)
leap_res = collect([leap_bin, "serve"])

for key in ("unused_var", "unknown_ident"):
    assert leap_res[key] == stock_res[key], (
        f"{key} code actions differ:\nstock={stock_res[key]}\nleap={leap_res[key]}"
    )

assert any("_unusedParam" in title for title, _ in leap_res["unused_var"]), leap_res["unused_var"]
assert any("ActionNs.myUniqueHelperFn" in title for title, _ in leap_res["unknown_ident"]), leap_res["unknown_ident"]
