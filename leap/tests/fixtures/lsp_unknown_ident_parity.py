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
import sys
import time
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

def useLocalNs : Nat := myUniqueHelperFn 3

def useUnopenedMod : Nat := extraSpecialValue 7

open OpenNs in
def useOpenNs : Nat := openNsHelper 1

open RenameNs renaming origHelper → renamedHelper in
def useRenamed : Nat := renamedHelper 2

def useShared : Nat := sharedHelperVal 5
"""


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


def collect(cmd: list[str], extra_env: dict[str, str] | None = None, check_stale: bool = False) -> dict:
    client = LspClient(cmd, project_dir, env=extra_env)
    client.start()
    try:
        client.initialize()
        client.did_open(main_uri, SRC, version=1)
        client.wait_for_diagnostics(main_uri, 1)
        client.request("$/lean/waitForILeans", {"textDocument": {"uri": main_uri}, "version": 1})
        out = {
            "change_to": request_actions(client, range_of(SRC, "myUniqueHelperFn 3", "myUniqueHelperFn")),
            "import_from": request_actions(client, range_of(SRC, "extraSpecialValue")),
            "open_ns": request_actions(client, range_of(SRC, "openNsHelper 1", "openNsHelper")),
            "renamed": request_actions(client, range_of(SRC, "renamedHelper 2", "renamedHelper")),
            "two_modules": request_actions(client, range_of(SRC, "sharedHelperVal 5", "sharedHelperVal")),
            "organize_imports": request_actions(
                client,
                range_of(SRC, "import Init"),
                only=["source.organizeImports"],
            ),
        }
        if check_stale:
            # 1. `didChange` between phase 1 and phase 2 must reject with ContentModified (-32801)
            #    rather than pairing phase-1 query results against v2's document.
            _, q = client.request_async(
                "textDocument/codeAction",
                {
                    "textDocument": {"uri": main_uri},
                    "range": range_of(SRC, "extraSpecialValue"),
                    "context": {"diagnostics": []},
                },
            )
            time.sleep(0.15)
            v2_src = SRC + "\n-- edited during codeAction delay\n"
            client.did_change(main_uri, 2, [{"text": v2_src}])
            stale_resp = q.get(timeout=5.0)
            assert "error" in stale_resp and stale_resp["error"]["code"] == -32801, (
                f"expected ContentModified (-32801) after didChange, got: {stale_resp}"
            )
            client.wait_for_diagnostics(main_uri, 2)

            # 2. `$/cancelRequest` during the 1s delay wakes immediately with RequestCancelled (-32800).
            t0 = time.monotonic()
            req_id, q2 = client.request_async(
                "textDocument/codeAction",
                {
                    "textDocument": {"uri": main_uri},
                    "range": range_of(v2_src, "extraSpecialValue"),
                    "context": {"diagnostics": []},
                },
            )
            time.sleep(0.15)
            client.notify("$/cancelRequest", {"id": req_id})
            cancel_resp = q2.get(timeout=3.0)
            elapsed = time.monotonic() - t0
            assert "error" in cancel_resp and cancel_resp["error"]["code"] == -32800, (
                f"expected RequestCancelled (-32800), got: {cancel_resp}"
            )
            assert elapsed < 0.9, f"$/cancelRequest waited for full 1s sleep ({elapsed:.2f}s)"

        client.did_close(main_uri)
        assert client.shutdown_and_exit() == 0
        return out
    finally:
        client.close()


main_file.parent.mkdir(parents=True, exist_ok=True)
main_file.write_text(SRC)

stock_env = {k: v for k, v in os.environ.items() if not k.startswith("LEAP_")}
stock_res = collect([stock_lake, "serve", "--", str(project_dir)], extra_env=stock_env)
leap_res = collect([leap_bin, "serve"], check_stale=True)

for key in ("change_to", "import_from", "open_ns", "renamed", "organize_imports"):
    assert leap_res[key] == stock_res[key], (
        f"{key} code actions differ:\nstock={stock_res[key]}\nleap={leap_res[key]}"
    )

# Tie-breaking order across equal-score modules is tracked separately (#715); compare as sets of actions.
assert sorted(leap_res["two_modules"], key=lambda a: a[0]) == sorted(
    stock_res["two_modules"], key=lambda a: a[0]
), f"two_modules code actions differ:\nstock={stock_res['two_modules']}\nleap={leap_res['two_modules']}"

assert any(
    title == "Change to ActionNs.myUniqueHelperFn" for title, _, _ in leap_res["change_to"]
), leap_res["change_to"]
assert any(
    title == "Import extraSpecialValue from App.Extra" for title, _, _ in leap_res["import_from"]
), leap_res["import_from"]
assert any(
    title == "Import OpenNs.openNsHelper from App.Extra" for title, _, _ in leap_res["open_ns"]
), leap_res["open_ns"]
assert any(
    title == "Import RenameNs.origHelper from App.Extra" for title, _, _ in leap_res["renamed"]
), leap_res["renamed"]
assert any(
    title == "Import sharedHelperVal from App.Extra" for title, _, _ in leap_res["two_modules"]
) and any(
    title == "Import sharedHelperVal from App.Extra2" for title, _, _ in leap_res["two_modules"]
), leap_res["two_modules"]
assert any(
    title == "Import all unambiguous unknown identifiers" for title, _, _ in leap_res["import_from"]
), leap_res["import_from"]
assert any(
    title == "Import all unambiguous unknown identifiers"
    and kind == "source.organizeImports"
    and edit is not None
    for title, kind, edit in leap_res["organize_imports"]
), leap_res["organize_imports"]
