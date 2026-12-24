"""Differential LSP test for linter `Try this:`, `#guard_msgs`, tactic, and `snap.msgLog` code actions."""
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
import Lean.Server.CodeActions

def withUnusedVar (unusedParam : Nat) : Nat := 1

theorem withSimp : 1 + 1 = 2 := by
  simp?

#guard_msgs in
#check Nat.zero

@[code_action_provider]
def msgCountProvider : Lean.Server.CodeActionProvider := fun _params snap => do
  let n := snap.msgLog.toArray.size
  if n == 0 then return #[]
  return #[{
    eager := { title := s!"Snapshot messages: {n}", kind? := some "quickfix" }
  }]

def withAnotherUnused (extraUnused : Nat) : Nat := 2

def syncMsg : Nat := by
  trace "hello"
  exact 1

#check Nat.succ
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
            "simp_q": resolve_actions(client, range_of(SRC, "simp?")),
            "guard_msgs": resolve_actions(client, range_of(SRC, "#guard_msgs")),
            "lint_only_msg_log": resolve_actions(client, range_of(SRC, "extraUnused")),
            "sync_def_msg_log": resolve_actions(client, range_of(SRC, "syncMsg")),
            "sync_check_msg_log": resolve_actions(client, range_of(SRC, "#check Nat.succ")),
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

for key in ("unused_var", "simp_q", "guard_msgs", "lint_only_msg_log", "sync_def_msg_log", "sync_check_msg_log"):
    assert leap_res[key] == stock_res[key], (
        f"{key} code actions differ:\nstock={stock_res[key]}\nleap={leap_res[key]}"
    )

assert any("_unusedParam" in title for title, _ in leap_res["unused_var"]), leap_res["unused_var"]
assert any("Try this:" in title for title, _ in leap_res["simp_q"]), leap_res["simp_q"]
assert any("#guard_msgs" in title for title, _ in leap_res["guard_msgs"]), leap_res["guard_msgs"]
assert any("_extraUnused" in title for title, _ in leap_res["lint_only_msg_log"]), leap_res["lint_only_msg_log"]
assert any(title == "Snapshot messages: 1" for title, _ in leap_res["sync_def_msg_log"]), leap_res["sync_def_msg_log"]
assert any(title == "Snapshot messages: 1" for title, _ in leap_res["sync_check_msg_log"]), leap_res["sync_check_msg_log"]
