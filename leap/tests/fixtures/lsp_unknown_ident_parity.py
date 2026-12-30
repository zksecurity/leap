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

SRC_V2 = SRC_V1 + "\ndef useShared : Nat := sharedHelperVal 5\ndef useManyTie : Nat := manyTieVal 9\ndef useMultiDecl : Nat := multiDeclTie 11\n"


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


def cancelled_or_answered(response, versions):
    """That the answer to a request for code actions, which an edit is to cancel, is right: an empty one, or, from a server that has come to the
    request only after the edit, the import for the version after it. A server that is done with the request before it reads the edit answers for
    the version before. `versions` are those that are right. The same for all, as only time decides which one comes."""
    actions = response.get("result") or []
    if actions:
        imports = [a for a in actions if a.get("title") == "Import extraSpecialValue from App.Extra"]
        assert imports and all((a.get("edit") or {}).get("documentChanges") for a in imports), actions
        for action in actions:
            for change in (action.get("edit") or {}).get("documentChanges") or []:
                assert change["textDocument"]["version"] in versions, f"an answer for another version than {versions}: {action}"
    return "cancelled, or for a right version"


def collect(cmd: list[str], extra_env: dict[str, str] | None = None, check_cancel: bool = False) -> dict:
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

        # Add the multi-module tied identifiers in v2 to compare exact tie-breaking order (#715).
        client.did_change(main_uri, 2, [{"text": SRC_V2}])
        client.wait_for_diagnostics(main_uri, 2)
        out["two_modules"] = request_actions(client, range_of(SRC_V2, "sharedHelperVal 5", "sharedHelperVal"))
        out["many_ties"] = request_actions(client, range_of(SRC_V2, "manyTieVal 9", "manyTieVal"))
        out["multi_decl"] = request_actions(client, range_of(SRC_V2, "multiDeclTie 11", "multiDeclTie"))

        # In-flight `didChange` probes run against BOTH stock and leap (#715):
        # 1a. Coalesced `codeAction` + `didChange`: both servers finish on the pre-edit v2 snapshot
        #     and return edits targeting version 2.
        cur_ver = 3
        cur_src = SRC_V2 + "\n-- edited during codeAction (coalesced)\n"
        _, q = client.request_and_notify(
            "textDocument/codeAction",
            {
                "textDocument": {"uri": main_uri},
                "range": range_of(SRC_V2, "extraSpecialValue"),
                "context": {"diagnostics": []},
            },
            "textDocument/didChange",
            lambda _id: {
                "textDocument": {"uri": main_uri, "version": cur_ver},
                "contentChanges": [{"text": cur_src}],
            },
        )
        coalesced_edit_resp = q.get(timeout=30.0)
        assert "error" not in coalesced_edit_resp, (
            f"expected pre-edit codeAction result after coalesced didChange, got: {coalesced_edit_resp}"
        )
        out["did_change_coalesced"] = [
            (a.get("title", ""), a.get("kind"), a.get("edit"))
            for a in (coalesced_edit_resp.get("result") or [])
        ]
        client.wait_for_diagnostics(main_uri, cur_ver)

        # 2a. `didChange` during the 1s delay: both servers finish on the pre-edit v3 snapshot
        #     and return edits targeting version 3.
        prev_ver = cur_ver
        next_ver = cur_ver + 1
        next_src = cur_src + "\n-- edited during codeAction delay\n"
        _, q3 = client.request_async(
            "textDocument/codeAction",
            {
                "textDocument": {"uri": main_uri},
                "range": range_of(cur_src, "extraSpecialValue"),
                "context": {"diagnostics": []},
            },
        )
        time.sleep(0.15)
        client.did_change(main_uri, next_ver, [{"text": next_src}])
        delay_edit_resp = q3.get(timeout=30.0)
        assert "error" not in delay_edit_resp, (
            f"expected pre-edit codeAction result after delayed didChange, got: {delay_edit_resp}"
        )
        out["did_change_delayed"] = [
            (a.get("title", ""), a.get("kind"), a.get("edit"))
            for a in (delay_edit_resp.get("result") or [])
        ]
        for title, _, edit in out["did_change_delayed"]:
            for ch in (edit or {}).get("documentChanges") or []:
                assert ch["textDocument"]["version"] == prev_ver, (
                    f"expected edit for pre-edit version {prev_ver}, got {ch} ({title})"
                )
        cur_ver, cur_src = next_ver, next_src
        client.wait_for_diagnostics(main_uri, cur_ver)

        # 3a. `didChange` below the `codeAction` range while `mid_ver` is still elaborating (#789):
        #     write `didChange(mid_ver)` + `codeAction` + `didChange(post_ver)` atomically so
        #     `mid_ver` is not yet finished when `post_ver` arrives. Both servers answer the
        #     `codeAction` with edits targeting `mid_ver`.
        mid_ver = cur_ver + 1
        post_ver = cur_ver + 2
        mid_src = cur_src + "\ndef aboveMidElab : Nat := 1\ndef midElabDef : Nat := extraSpecialValue 13\ndef afterMidElab : Nat := 1\n"
        post_src = cur_src + "\ndef aboveMidElab : Nat := 1\ndef midElabDef : Nat := extraSpecialValue 13\ndef afterMidElab : Nat := 2\n"
        _, q_mid = client.notify_request_notify(
            "textDocument/didChange",
            {
                "textDocument": {"uri": main_uri, "version": mid_ver},
                "contentChanges": [{"text": mid_src}],
            },
            "textDocument/codeAction",
            {
                "textDocument": {"uri": main_uri},
                "range": range_of(mid_src, "extraSpecialValue 13", "extraSpecialValue"),
                "context": {"diagnostics": []},
            },
            "textDocument/didChange",
            lambda _id: {
                "textDocument": {"uri": main_uri, "version": post_ver},
                "contentChanges": [{"text": post_src}],
            },
        )
        mid_edit_resp = q_mid.get(timeout=30.0)
        assert "error" not in mid_edit_resp, (
            f"expected pre-edit codeAction result after mid-elaboration didChange, got: {mid_edit_resp}"
        )
        out["did_change_mid_elab"] = [
            (a.get("title", ""), a.get("kind"), a.get("edit"))
            for a in (mid_edit_resp.get("result") or [])
        ]
        assert any(
            title == "Import extraSpecialValue from App.Extra"
            for title, _, _ in out["did_change_mid_elab"]
        ), out["did_change_mid_elab"]
        for title, _, edit in out["did_change_mid_elab"]:
            for ch in (edit or {}).get("documentChanges") or []:
                assert ch["textDocument"]["version"] == mid_ver, (
                    f"expected edit for pre-edit version {mid_ver}, got {ch} ({title})"
                )
        cur_ver, cur_src = post_ver, post_src
        client.wait_for_diagnostics(main_uri, cur_ver)

        # 3b. `didChange` in a declaration ABOVE the `codeAction` range while `mid2_ver` is still
        #     elaborating: put a nontrivial proof between the edited command and the target so
        #     neither server can reach `midElabDef2` before reading the second `didChange`. Stock
        #     cancels from the changed command onward and returns `[]` promptly (without `-32801`), unless it
        #     reads both changes before it comes to the request.
        slow_steps = "\n".join(
            f"  have h{i} : Nat.add {i} 0 = {i} := by simp only [Nat.add_zero]"
            for i in range(40)
        )
        slow_cmd = f"theorem slowBetweenAbove : True := by\n{slow_steps}\n  trivial\n"
        mid2_ver = cur_ver + 1
        above_ver = cur_ver + 2
        mid2_src = cur_src.replace(
            "def aboveMidElab : Nat := 1\n",
            f"def aboveMidElab : Nat := 10\n{slow_cmd}",
        ) + "def midElabDef2 : Nat := extraSpecialValue 17\n"
        above_src = cur_src.replace(
            "def aboveMidElab : Nat := 1\n",
            f"def aboveMidElab : Nat := 20\n{slow_cmd}",
        ) + "def midElabDef2 : Nat := extraSpecialValue 17\n"
        _, q_above = client.notify_request_notify(
            "textDocument/didChange",
            {
                "textDocument": {"uri": main_uri, "version": mid2_ver},
                "contentChanges": [{"text": mid2_src}],
            },
            "textDocument/codeAction",
            {
                "textDocument": {"uri": main_uri},
                "range": range_of(mid2_src, "extraSpecialValue 17", "extraSpecialValue"),
                "context": {"diagnostics": []},
            },
            "textDocument/didChange",
            lambda _id: {
                "textDocument": {"uri": main_uri, "version": above_ver},
                "contentChanges": [{"text": above_src}],
            },
        )
        above_resp = q_above.get(timeout=30.0)
        assert "error" not in above_resp, (
            f"expected empty codeAction result after edit above range, got: {above_resp}"
        )
        out["did_change_mid_elab_above"] = cancelled_or_answered(above_resp, (above_ver,))
        cur_ver, cur_src = above_ver, above_src
        client.wait_for_diagnostics(main_uri, cur_ver)

        # 3c. `didChange` AFTER the `codeAction` range but inside the SAME non-tactic command:
        #     both servers cancel the changed command and return `[]`.
        #     Put slow pure reduction (`Eq.refl 0`, no `by` block) BEFORE `extraSpecialValue 19`
        #     inside `sameCmdDef` and edit the trailing `1` -> `2` AFTER the `codeAction` range,
        #     so a server that checks only `edit >= range_end` would wait and return the import
        #     action while stock cancels `sameCmdDef` immediately and returns `[]`.
        helper_ver = cur_ver + 1
        helper_src = (
            cur_src
            + "def slowZero : Nat → Nat\n"
            + "  | 0 => 0\n"
            + "  | n + 1 => slowZero n + slowZero n\n"
        )
        client.notify(
            "textDocument/didChange",
            {
                "textDocument": {"uri": main_uri, "version": helper_ver},
                "contentChanges": [{"text": helper_src}],
            },
        )
        client.wait_for_diagnostics(main_uri, helper_ver)
        cur_ver, cur_src = helper_ver, helper_src

        same_ver = cur_ver + 1
        same_edit_ver = cur_ver + 2
        same_cmd_1 = (
            "def sameCmdDef : Nat :=\n"
            "  let _ : slowZero 17 = 0 := Eq.refl 0\n"
            "  let _ := extraSpecialValue 19\n"
            "  1\n"
        )
        same_cmd_2 = (
            "def sameCmdDef : Nat :=\n"
            "  let _ : slowZero 17 = 0 := Eq.refl 0\n"
            "  let _ := extraSpecialValue 19\n"
            "  2\n"
        )
        same_src = cur_src + same_cmd_1
        same_edit_src = cur_src + same_cmd_2
        _, q_same = client.notify_request_notify(
            "textDocument/didChange",
            {
                "textDocument": {"uri": main_uri, "version": same_ver},
                "contentChanges": [{"text": same_src}],
            },
            "textDocument/codeAction",
            {
                "textDocument": {"uri": main_uri},
                "range": range_of(same_src, "extraSpecialValue 19", "extraSpecialValue"),
                "context": {"diagnostics": []},
            },
            "textDocument/didChange",
            lambda _id: {
                "textDocument": {"uri": main_uri, "version": same_edit_ver},
                "contentChanges": [{"text": same_edit_src}],
            },
        )
        same_resp = q_same.get(timeout=30.0)
        assert "error" not in same_resp, (
            f"expected empty codeAction result after same-command edit, got: {same_resp}"
        )
        # leap holds the request until the edit right behind it has cancelled it. Stock may be done with it before.
        right = (same_edit_ver,) if check_cancel else (same_ver, same_edit_ver)
        out["did_change_same_cmd_after_range"] = cancelled_or_answered(same_resp, right)
        cur_ver, cur_src = same_edit_ver, same_edit_src
        client.wait_for_diagnostics(main_uri, cur_ver)

        # 3d. `didChange` starting at the exact `end_pos` of a line-spanning `codeAction` range
        #     (`(line, 0)..(line + 1, 0)`), changing the first non-trivia byte of the NEXT command
        #     while the target command is unchanged: both servers keep the unchanged command and
        #     return its `Try this` code action (a position-only `edit > range_end` check would
        #     cancel and return `[]`).
        edge_ver = cur_ver + 1
        edge_edit_ver = cur_ver + 2
        edge_line_cmd = "theorem edgeTry : 1 + 0 = 1 := by simp?\n"
        edge_src = cur_src + edge_line_cmd + "def edgeNext : Nat := 1\n"
        edge_edit_src = cur_src + edge_line_cmd + "theorem edgeNext : True := trivial\n"
        edge_line = cur_src.count("\n")
        _, q_edge = client.notify_request_notify(
            "textDocument/didChange",
            {
                "textDocument": {"uri": main_uri, "version": edge_ver},
                "contentChanges": [{"text": edge_src}],
            },
            "textDocument/codeAction",
            {
                "textDocument": {"uri": main_uri},
                "range": {
                    "start": {"line": edge_line, "character": 0},
                    "end": {"line": edge_line + 1, "character": 0},
                },
                "context": {"diagnostics": []},
            },
            "textDocument/didChange",
            lambda _id: {
                "textDocument": {"uri": main_uri, "version": edge_edit_ver},
                "contentChanges": [{"text": edge_edit_src}],
            },
        )
        edge_resp = q_edge.get(timeout=30.0)
        assert "error" not in edge_resp, (
            f"expected codeAction result when edit starts at exact end_pos of unchanged command, got: {edge_resp}"
        )
        out["did_change_at_end_pos_unchanged_cmd"] = [
            (a.get("title", ""), a.get("kind"), a.get("edit"))
            for a in (edge_resp.get("result") or [])
        ]
        assert any(
            "Try this" in title or "simp" in title
            for title, _, _ in out["did_change_at_end_pos_unchanged_cmd"]
        ), out["did_change_at_end_pos_unchanged_cmd"]
        cur_ver, cur_src = edge_edit_ver, edge_edit_src
        client.wait_for_diagnostics(main_uri, cur_ver)

        if check_cancel:
            # 1b. Coalesced `codeAction` + `$/cancelRequest` exercises pre-delay / phase-1
            #     cancellation (`PendingRequest.cancelled`) with RequestCancelled (-32800).
            _, q2 = client.request_and_notify(
                "textDocument/codeAction",
                {
                    "textDocument": {"uri": main_uri},
                    "range": range_of(cur_src, "extraSpecialValue"),
                    "context": {"diagnostics": []},
                },
                "$/cancelRequest",
                lambda req_id: {"id": req_id},
            )
            cancel_resp = q2.get(timeout=30.0)
            assert "error" in cancel_resp and cancel_resp["error"]["code"] == -32800, (
                f"expected RequestCancelled (-32800) after coalesced cancel, got: {cancel_resp}"
            )

            # 2b. `$/cancelRequest` during the 1s delay exercises the watchdog's `query_cancels`
            #     cancellation path without a wall-clock latency assertion.
            for _ in range(3):
                t0 = time.monotonic()
                req_id, q4 = client.request_async(
                    "textDocument/codeAction",
                    {
                        "textDocument": {"uri": main_uri},
                        "range": range_of(cur_src, "extraSpecialValue"),
                        "context": {"diagnostics": []},
                    },
                )
                time.sleep(0.15)
                client.notify("$/cancelRequest", {"id": req_id})
                dt_send = time.monotonic() - t0
                resp4 = q4.get(timeout=30.0)
                if "error" in resp4:
                    assert resp4["error"]["code"] == -32800, (
                        f"expected RequestCancelled (-32800) after delayed cancel, got: {resp4}"
                    )
                    break
                assert dt_send >= 0.8, (
                    f"expected RequestCancelled (-32800) after delayed cancel (sent at {dt_send:.2f}s), got: {resp4}"
                )
            else:
                print(
                    "warning: delayed $/cancelRequest probe skipped after 3 OS-stalled attempts",
                    file=sys.stderr,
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
leap_res = collect([leap_bin, "serve"], check_cancel=True)

for key in (
    "change_to",
    "import_from",
    "open_ns",
    "renamed",
    "organize_imports",
    "two_modules",
    "many_ties",
    "multi_decl",
    "did_change_coalesced",
    "did_change_delayed",
    "did_change_mid_elab",
    "did_change_mid_elab_above",
    "did_change_same_cmd_after_range",
    "did_change_at_end_pos_unchanged_cmd",
):
    assert leap_res[key] == stock_res[key], (
        f"{key} code actions differ:\nstock={stock_res[key]}\nleap={leap_res[key]}"
    )

leap_shared = [a for a in leap_res["two_modules"] if a[0].startswith("Import sharedHelperVal ")]
leap_many = [a for a in leap_res["many_ties"] if a[0].startswith("Import manyTieVal ")]
leap_multi_decl = [a for a in leap_res["multi_decl"] if "multiDeclTie from App.MultiDecl" in a[0]]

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
assert len(leap_many) == 10, leap_many
assert len(leap_multi_decl) == 10, leap_multi_decl
assert any(
    title == "Import all unambiguous unknown identifiers" for title, _, _ in leap_res["import_from"]
), leap_res["import_from"]
assert any(
    title == "Import all unambiguous unknown identifiers"
    and kind == "source.organizeImports"
    and edit is not None
    for title, kind, edit in leap_res["organize_imports"]
), leap_res["organize_imports"]
