"""Differential LSP test for mid-elaboration viewport/cursor requests, stateful inlay hints,
and partial streaming refresh against stock Lean 4.37."""
import os
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient, path_to_uri

leap_bin, stock_lake, project = sys.argv[1:]
project_dir = Path(project).resolve()
main_file = project_dir / "App" / "Main.lean"
main_uri = path_to_uri(main_file)

FAST_TAIL = """\
def tailVal : Nat := 1
theorem tailProof : tailVal = 1 := rfl
"""

SLOW_TAIL = """\
def slowTail : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | n + 1, acc => go n (acc + 1)
  go 20000 0

theorem tailProof : slowTail = 20000 := by
  decide
"""

BASE_PREFIX = """\
import Lean.Elab.Command

/-! # Module doc heading
With **bold**, *italic*, `inline code`, and [a link](https://example.com).
-/

-- Emit a custom `Lean.Elab.InlayHint` directly so this fixture exercises LSP
-- `InlayHintState` caching, edit shifting, and refresh independently of #928
-- (native auto-bound implicit inlay hints).
elab "#emit_hint" : command => do
  let ref ← Lean.getRef
  let some pos := ref.getTailPos? | return
  Lean.Elab.pushInfoLeaf <| .ofCustomInfo ({
    position := pos
    label := .name " : hint"
    kind? := some .type
    textEdits := #[{ range := ⟨pos, pos⟩, newText := " : hint" }]
    lctx := {}
    : Lean.Elab.InlayHint
  }).toCustomInfo

#emit_hint

/-- Docstring for `topVal` with `x` and **emphasis**. -/
def topVal (x y : Nat) : Nat :=
  let rec loop : Nat → Nat
    | 0 => x + y + x
    | n + 1 => loop n
  loop (x.succ |>.pred)

theorem topTry : 1 + 0 = 1 := by
  simp?

theorem topSorry : True := by
  sorry

def topComp (n : Nat) : Nat := n.su

"""

V1_SRC = BASE_PREFIX + FAST_TAIL


def pos_of(text: str, needle: str, offset: int = 0) -> dict:
    idx = text.index(needle) + offset
    prefix = text[:idx]
    line = prefix.count("\n")
    last_nl = prefix.rfind("\n")
    return {"line": line, "character": idx if last_nl < 0 else idx - last_nl - 1}


def wait_server_request(client: LspClient, method: str, start_idx: int, timeout: float = 10.0) -> bool:
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        for msg in list(client.server_requests)[start_idx:]:
            if msg.get("method") == method:
                return True
        time.sleep(0.02)
    return False


def count_server_requests(client: LspClient, method: str, start_idx: int) -> int:
    with client._lock:
        reqs = list(client.server_requests)[start_idx:]
    return sum(1 for msg in reqs if msg.get("method") == method)


def has_progress_done(client: LspClient, uri: str, version: int) -> bool:
    with client._lock:
        events = list(client.progress_events)
    for p in events:
        td = p.get("textDocument") or {}
        if td.get("uri") == uri and td.get("version") == version and p.get("processing") == []:
            return True
    return False


def collect(label: str, cmd: list[str], extra_env: dict[str, str] | None = None) -> dict:
    client = LspClient(cmd, project_dir, label=label, env=extra_env)
    client.start()
    try:
        client.initialize(main_uri)
        client.did_open(main_uri, V1_SRC, version=1)
        client.wait_for_diagnostics(main_uri, 1)

        # 1. Baseline responses on v1 (complete document), including inlay hints and full semantic tokens.
        v1_lines = V1_SRC.count("\n")
        sem_v1 = client.request("textDocument/semanticTokens/full", {"textDocument": {"uri": main_uri}})
        assert "error" not in sem_v1, (label, sem_v1)
        inlay_v1 = client.request(
            "textDocument/inlayHint",
            {
                "textDocument": {"uri": main_uri},
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": v1_lines, "character": 0}},
            },
        )
        assert "error" not in inlay_v1, (label, inlay_v1)
        inlay_v1_res = inlay_v1.get("result") or []
        assert len(inlay_v1_res) == 1, (label, "expected inlayHint from #emit_hint", inlay_v1_res)

        # Scroll query on a sub-range that excludes `#emit_hint` (should reuse cached hints).
        top_val_line = pos_of(V1_SRC, "def topVal")["line"]
        inlay_scroll = client.request(
            "textDocument/inlayHint",
            {
                "textDocument": {"uri": main_uri},
                "range": {"start": {"line": top_val_line, "character": 0}, "end": {"line": v1_lines, "character": 0}},
            },
        )
        assert "error" not in inlay_scroll, (label, inlay_scroll)

        # 2. Range didChange inserting a line above `#emit_hint` and swapping in `SLOW_TAIL`:
        #    the first `inlayHint` after the edit must immediately return the shifted hint at
        #    line + 1 (matching stock) while the tail is still elaborating, and arm
        #    `workspace/inlayHint/refresh`.
        srv_mark_v2 = len(client.server_requests)
        inserted = "-- shifted line\n"
        v2_fast_src = V1_SRC.replace("#emit_hint\n", inserted + "#emit_hint\n", 1)
        v2_src = v2_fast_src.replace(FAST_TAIL, SLOW_TAIL, 1)
        insert_pos = pos_of(V1_SRC, "#emit_hint")
        tail_start_v2 = pos_of(v2_fast_src, "def tailVal")
        tail_end_v2 = {"line": v2_fast_src.count("\n"), "character": 0}
        client.did_change(
            main_uri,
            2,
            [
                {"range": {"start": insert_pos, "end": insert_pos}, "text": inserted},
                {"range": {"start": tail_start_v2, "end": tail_end_v2}, "text": SLOW_TAIL},
            ],
        )
        inlay_v2_first = client.request(
            "textDocument/inlayHint",
            {
                "textDocument": {"uri": main_uri},
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": v2_src.count("\n"), "character": 0}},
            },
        )
        assert "error" not in inlay_v2_first, (label, inlay_v2_first)
        saw_inlay_refresh = wait_server_request(client, "workspace/inlayHint/refresh", srv_mark_v2, timeout=5.0)
        # Immediately issue the refreshed inlayHint request during the 3000ms post-edit delay:
        # while it is in flight (~2.5s, >4x the 500ms interval), `workspace/inlayHint/refresh` does
        # not fire again and again.
        in_flight_mark = len(client.server_requests)
        inlay_v2_second = client.request(
            "textDocument/inlayHint",
            {
                "textDocument": {"uri": main_uri},
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": v2_src.count("\n"), "character": 0}},
            },
        )
        in_flight_inlay_refreshes = count_server_requests(client, "workspace/inlayHint/refresh", in_flight_mark)
        assert "error" not in inlay_v2_second, (label, inlay_v2_second)
        client.wait_for_diagnostics(main_uri, 2)
        # After v2 finishes, a complete inlayHint response (`isComplete = true`) disarms refresh.
        inlay_v2_complete = client.request(
            "textDocument/inlayHint",
            {
                "textDocument": {"uri": main_uri},
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": v2_src.count("\n"), "character": 0}},
            },
        )
        assert "error" not in inlay_v2_complete, (label, inlay_v2_complete)
        post_complete_mark = len(client.server_requests)
        time.sleep(0.8)
        post_complete_inlay_refreshes = count_server_requests(client, "workspace/inlayHint/refresh", post_complete_mark)

        # 3. Replace `SLOW_TAIL` with another slow tail (`SLOW_TAIL_3`, v3) and immediately send
        #    viewport/cursor requests on the reused prefix: documentHighlight, semanticTokens/range,
        #    codeAction, and completionItem/resolve. All four must answer BEFORE v3 finishes!
        slow_tail_3 = SLOW_TAIL.replace("20000", "20002")
        v3_src = v2_fast_src.replace(FAST_TAIL, slow_tail_3, 1)
        hl_pos = pos_of(v3_src, "x + y + x", 0)
        simp_pos = pos_of(v3_src, "simp?", 0)
        simp_end = pos_of(v3_src, "simp?", 5)
        comp_pos_v3 = pos_of(v3_src, "n.su", 4)
        comp_v2 = client.request(
            "textDocument/completion",
            {"textDocument": {"uri": main_uri}, "position": comp_pos_v3},
        )
        assert "error" not in comp_v2, (label, comp_v2)
        succ_item_v3 = next(
            (it for it in (comp_v2.get("result") or {}).get("items", []) if it.get("label") == "succ"),
            None,
        )
        assert succ_item_v3 is not None, (label, comp_v2)

        tail_start = pos_of(v2_src, "def slowTail")
        tail_end = {"line": v2_src.count("\n"), "character": 0}
        client.did_change(
            main_uri,
            3,
            [{"range": {"start": tail_start, "end": tail_end}, "text": slow_tail_3}],
        )
        id_hl, q_hl = client.request_async(
            "textDocument/documentHighlight",
            {"textDocument": {"uri": main_uri}, "position": hl_pos},
        )
        id_sr, q_sr = client.request_async(
            "textDocument/semanticTokens/range",
            {
                "textDocument": {"uri": main_uri},
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": simp_pos["line"] + 1, "character": 0}},
            },
        )
        id_ca, q_ca = client.request_async(
            "textDocument/codeAction",
            {
                "textDocument": {"uri": main_uri},
                "range": {"start": simp_pos, "end": simp_end},
                "context": {"diagnostics": []},
            },
        )
        id_cr, q_cr = client.request_async("completionItem/resolve", succ_item_v3)

        answered_before_done = {}
        r_hl = client.await_response("textDocument/documentHighlight", id_hl, q_hl)
        answered_before_done["documentHighlight"] = not has_progress_done(client, main_uri, 3)
        r_sr = client.await_response("textDocument/semanticTokens/range", id_sr, q_sr)
        answered_before_done["semanticTokens/range"] = not has_progress_done(client, main_uri, 3)
        r_ca = client.await_response("textDocument/codeAction", id_ca, q_ca)
        answered_before_done["codeAction"] = not has_progress_done(client, main_uri, 3)
        r_cr = client.await_response("completionItem/resolve", id_cr, q_cr)
        answered_before_done["completionItem/resolve"] = not has_progress_done(client, main_uri, 3)

        for name, r in (("documentHighlight", r_hl), ("semanticTokens/range", r_sr), ("codeAction", r_ca), ("completionItem/resolve", r_cr)):
            assert "error" not in r, (label, name, r)

        client.wait_for_diagnostics(main_uri, 3)

        # 4. semanticTokens/full interrupted by a didChange:
        #    Both stock and Leap return a partial SemanticTokens result over the finished pre-edit
        #    prefix and arm workspace/semanticTokens/refresh.
        srv_mark_v4 = len(client.server_requests)
        v4_src = v2_fast_src.replace(FAST_TAIL, SLOW_TAIL.replace("20000", "20001"), 1)
        client.did_change(main_uri, 4, [{"text": v4_src}])
        id_sf, q_sf = client.request_and_notify(
            "textDocument/semanticTokens/full",
            {"textDocument": {"uri": main_uri}},
            "textDocument/didChange",
            lambda _rid: {
                "textDocument": {"uri": main_uri, "version": 5},
                "contentChanges": [{"text": v2_fast_src}],
            },
        )
        r_sf = client.await_response("textDocument/semanticTokens/full", id_sf, q_sf)
        assert "error" not in r_sf and isinstance((r_sf.get("result") or {}).get("data"), list), (label, r_sf)
        assert len(r_sf["result"]["data"]) > 0, (label, "expected non-empty partial semantic tokens", r_sf)
        saw_sem_refresh = wait_server_request(client, "workspace/semanticTokens/refresh", srv_mark_v4, timeout=5.0)
        client.wait_for_diagnostics(main_uri, 5)
        sem_v5 = client.request("textDocument/semanticTokens/full", {"textDocument": {"uri": main_uri}})
        assert "error" not in sem_v5, (label, sem_v5)

        client.did_close(main_uri)
        assert client.shutdown_and_exit() == 0

        return {
            "sem_v1": sem_v1.get("result"),
            "sem_v5": sem_v5.get("result"),
            "inlay_v1": inlay_v1_res,
            "inlay_scroll": inlay_scroll.get("result"),
            "inlay_v2_first": inlay_v2_first.get("result"),
            "inlay_v2_second": inlay_v2_second.get("result"),
            "saw_inlay_refresh": saw_inlay_refresh,
            "in_flight_inlay_refreshes": in_flight_inlay_refreshes,
            "post_complete_inlay_refreshes": post_complete_inlay_refreshes,
            "hl": r_hl.get("result"),
            "sr": r_sr.get("result"),
            "ca_titles": [a.get("title") for a in (r_ca.get("result") or [])],
            "cr_detail": (r_cr.get("result") or {}).get("detail"),
            "answered_before_done": answered_before_done,
            "saw_sem_refresh": saw_sem_refresh,
        }
    finally:
        client.close()


main_file.parent.mkdir(parents=True, exist_ok=True)
main_file.write_text(V1_SRC)

stock_env = {k: v for k, v in os.environ.items() if not k.startswith("LEAP_")}
stock_res = collect("stock", [stock_lake, "serve", "--", str(project_dir)], extra_env=stock_env)
leap_res = collect("leap", [leap_bin, "serve"])

for key in ("sem_v1", "sem_v5", "inlay_v1", "inlay_scroll", "inlay_v2_first", "inlay_v2_second", "hl", "sr", "ca_titles", "cr_detail"):
    assert leap_res[key] == stock_res[key], (
        f"{key} mismatch:\nstock={stock_res[key]}\nleap={leap_res[key]}"
    )

assert leap_res["saw_inlay_refresh"] and stock_res["saw_inlay_refresh"], (
    f"expected workspace/inlayHint/refresh: stock={stock_res['saw_inlay_refresh']} leap={leap_res['saw_inlay_refresh']}"
)
# On a busy machine the 500ms can pass before the server has read the request, and it then sends one more refresh.
assert leap_res["in_flight_inlay_refreshes"] <= 1 and stock_res["in_flight_inlay_refreshes"] <= 1, (
    f"repeated refresh while inlayHint in flight: stock={stock_res['in_flight_inlay_refreshes']} leap={leap_res['in_flight_inlay_refreshes']}"
)
assert leap_res["post_complete_inlay_refreshes"] == 0 and stock_res["post_complete_inlay_refreshes"] == 0, (
    f"unexpected refresh after complete inlayHint: stock={stock_res['post_complete_inlay_refreshes']} leap={leap_res['post_complete_inlay_refreshes']}"
)
assert leap_res["saw_sem_refresh"] and stock_res["saw_sem_refresh"], (
    f"expected workspace/semanticTokens/refresh: stock={stock_res['saw_sem_refresh']} leap={leap_res['saw_sem_refresh']}"
)
for name, before in leap_res["answered_before_done"].items():
    assert before, f"leap {name} waited for v3 fileProgress done: {leap_res['answered_before_done']}"
assert len(leap_res["hl"]) >= 3, leap_res["hl"]
assert len(leap_res["sr"]["data"]) > 0, leap_res["sr"]
assert any("Try this" in t for t in leap_res["ca_titles"]), leap_res["ca_titles"]
assert leap_res["cr_detail"], leap_res["cr_detail"]
