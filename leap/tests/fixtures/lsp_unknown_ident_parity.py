"""Differential LSP test for UnknownIdentifier code actions:
- `Change to <fullName>` on an in-environment namespace declaration
- `Import <decl> from <mod>` on an unopened workspace `.ilean` module
- Open-namespace (`open OpenNs in ...`) and renamed (`open RenameNs renaming ...`) cases
- Two unopened modules defining the same name (`App.Extra` and `App.Extra2`)
- `Import all unambiguous unknown identifiers` (quickfix & source.organizeImports) + `codeAction/resolve`
- `codeAction/resolve` on eager `unknownIdentifiers` actions
- `didChange` and `$/cancelRequest` during the 1s delay never apply stale edits or hang
"""
import os
import queue
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient, lsp_encode

leap_bin, stock_lake, project = sys.argv[1:]
project_dir = Path(project)
main_file = project_dir / "App" / "Main.lean"
main_uri = main_file.resolve().as_uri()

SRC_V1 = """\
import Init

namespace ActionNs
def myUniqueHelperFn (n : Nat) : Nat := n + 1
end ActionNs

namespace OpenNs
def openNsDummy : Nat := 0
end OpenNs

namespace RenameNs
def origLocalHelper (n : Nat) : Nat := n + 4
end RenameNs

def useLocalNs : Nat := myUniqueHelperFn 3

def useUnopenedMod : Nat := extraSpecialValue 7

open OpenNs in
def useOpenNs : Nat := openNsHelper 1

open RenameNs renaming origLocalHelper → renamedHelper in
def useRenamed : Nat := renamedHelpr 2
"""

SRC_V2 = SRC_V1 + "\ndef useShared : Nat := sharedHelperVal 5\n"


def range_of(text: str, needle: str, target: str | None = None) -> dict:
    idx = text.index(needle)
    end = idx + len(target if target is not None else needle)
    def to_pos(i: int) -> dict:
        prefix = text[:i]
        line = prefix.count("\n")
        last_nl = prefix.rfind("\n")
        return {"line": line, "character": i if last_nl < 0 else i - last_nl - 1}
    return {"start": to_pos(idx), "end": to_pos(end)}


def request_actions(client: LspClient, rng: dict, only: list[str] | None = None) -> list[tuple[str, str | None, dict | None]]:
    ctx: dict = {"diagnostics": []}
    if only is not None:
        ctx["only"] = only
    resp = client.request(
        "textDocument/codeAction",
        {
            "textDocument": {"uri": main_uri},
            "range": rng,
            "context": ctx,
        },
    )
    assert "error" not in resp, resp
    out = []
    for act in resp.get("result") or []:
        if act.get("data") is not None:
            r = client.request("codeAction/resolve", act)
            assert "error" not in r, r
            act = r["result"]
        out.append((act.get("title", ""), act.get("kind"), act.get("edit")))
    return out


def request_and_notify(client: LspClient, method: str, params: dict, notify_method: str, notify_params_fn):
    """Write a request and follow-up notification in one stdin write so the server receives both
    without a scheduler-dependent gap between them."""
    with client._lock:
        req_id = client._next_id
        client._next_id += 1
        q: queue.Queue = queue.Queue()
        client._pending[req_id] = q
        payload = lsp_encode({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params}) + lsp_encode(
            {"jsonrpc": "2.0", "method": notify_method, "params": notify_params_fn(req_id)}
        )
        assert client.proc and client.proc.stdin
        client.proc.stdin.write(payload)
        client.proc.stdin.flush()
    return req_id, q


def collect(cmd: list[str], extra_env: dict[str, str] | None = None, check_stale: bool = False) -> dict:
    client = LspClient(cmd, project_dir, env=extra_env)
    client.start()
    try:
        client.initialize()
        client.did_open(main_uri, SRC_V1, version=1)
        client.wait_for_diagnostics(main_uri, 1)
        client.request("$/lean/waitForILeans", {"textDocument": {"uri": main_uri}, "version": 1})
        out = {
            "change_to": request_actions(client, range_of(SRC_V1, "myUniqueHelperFn 3", "myUniqueHelperFn")),
            "import_from": request_actions(client, range_of(SRC_V1, "extraSpecialValue")),
            "open_ns": request_actions(client, range_of(SRC_V1, "openNsHelper 1", "openNsHelper")),
            "renamed": request_actions(client, range_of(SRC_V1, "renamedHelpr 2", "renamedHelpr")),
            "organize_imports": request_actions(
                client,
                range_of(SRC_V1, "import Init"),
                only=["source.organizeImports"],
            ),
        }

        # Add the two-module ambiguous identifier in v2 so v1's `Import all` is unaffected by tie order (#715).
        client.did_change(main_uri, 2, [{"text": SRC_V2}])
        client.wait_for_diagnostics(main_uri, 2)
        out["two_modules"] = request_actions(client, range_of(SRC_V2, "sharedHelperVal 5", "sharedHelperVal"))

        if check_stale:
            # 1. `didChange` while `codeAction` is in flight rejects with ContentModified (-32801)
            #    rather than pairing phase-1 query results against v3's document.
            #    This `-32801` assertion is leap's own behavior, not stock's (stock finishes on
            #    its old document snapshot; tracked in #715).
            v3_src = SRC_V2 + "\n-- edited during codeAction delay\n"
            _, q = request_and_notify(
                client,
                "textDocument/codeAction",
                {
                    "textDocument": {"uri": main_uri},
                    "range": range_of(SRC_V2, "extraSpecialValue"),
                    "context": {"diagnostics": []},
                },
                "textDocument/didChange",
                lambda _id: {
                    "textDocument": {"uri": main_uri, "version": 3},
                    "contentChanges": [{"text": v3_src}],
                },
            )
            stale_resp = q.get(timeout=30.0)
            assert "error" in stale_resp and stale_resp["error"]["code"] == -32801, (
                f"expected ContentModified (-32801) after didChange, got: {stale_resp}"
            )
            client.wait_for_diagnostics(main_uri, 3)

            # 2. `$/cancelRequest` while `codeAction` is in flight returns RequestCancelled (-32800).
            _, q2 = request_and_notify(
                client,
                "textDocument/codeAction",
                {
                    "textDocument": {"uri": main_uri},
                    "range": range_of(v3_src, "extraSpecialValue"),
                    "context": {"diagnostics": []},
                },
                "$/cancelRequest",
                lambda req_id: {"id": req_id},
            )
            cancel_resp = q2.get(timeout=30.0)
            assert "error" in cancel_resp and cancel_resp["error"]["code"] == -32800, (
                f"expected RequestCancelled (-32800), got: {cancel_resp}"
            )

        client.did_close(main_uri)
        assert client.shutdown_and_exit() == 0
        return out
    finally:
        client.close()


main_file.parent.mkdir(parents=True, exist_ok=True)
main_file.write_text(SRC_V1)

stock_env = {k: v for k, v in os.environ.items() if not k.startswith("LEAP_")}
stock_res = collect([stock_lake, "serve", "--", str(project_dir)], extra_env=stock_env)
leap_res = collect([leap_bin, "serve"], check_stale=True)

for key in ("change_to", "import_from", "open_ns", "renamed", "organize_imports"):
    assert leap_res[key] == stock_res[key], (
        f"{key} code actions differ:\nstock={stock_res[key]}\nleap={leap_res[key]}"
    )

# Compare the individual `Import sharedHelperVal from ...` actions as a set (tie-breaking order is #715).
leap_shared = sorted([a for a in leap_res["two_modules"] if a[0].startswith("Import sharedHelperVal ")], key=lambda a: a[0])
stock_shared = sorted([a for a in stock_res["two_modules"] if a[0].startswith("Import sharedHelperVal ")], key=lambda a: a[0])
assert leap_shared == stock_shared, f"two_modules code actions differ:\nstock={stock_shared}\nleap={leap_shared}"

assert any(
    title == "Change to ActionNs.myUniqueHelperFn" for title, _, _ in leap_res["change_to"]
), leap_res["change_to"]
assert any(
    title == "Import extraSpecialValue from App.Extra" for title, _, _ in leap_res["import_from"]
), leap_res["import_from"]
assert any(
    title == "Import openNsHelper from App.Extra" for title, _, _ in leap_res["open_ns"]
), leap_res["open_ns"]
assert any(
    title == "Change to renamedHelper" for title, _, _ in leap_res["renamed"]
), leap_res["renamed"]
assert len(leap_shared) == 2, leap_shared
assert any(
    title == "Import all unambiguous unknown identifiers" for title, _, _ in leap_res["import_from"]
), leap_res["import_from"]
assert any(
    title == "Import all unambiguous unknown identifiers"
    and kind == "source.organizeImports"
    and edit is not None
    for title, kind, edit in leap_res["organize_imports"]
), leap_res["organize_imports"]
