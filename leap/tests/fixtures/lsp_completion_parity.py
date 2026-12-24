"""Differential LSP completion test comparing leap against stock Lean 4.37."""
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

leap_bin, stock_lake, project = sys.argv[1:]
project_dir = Path(project)
helper = project_dir / "App" / "Helper.lean"
main_file = project_dir / "App" / "Main.lean"
main_uri = main_file.resolve().as_uri()

HELPER_SRC = """\
namespace AppHelper

abbrev MyFn := Nat -> Nat
def aliasedFn : MyFn := fun n => n + 1

@[deprecated "use aliasedFn" (since := "2026-01-01")]
def legacyFn : Nat := 7

inductive MyColor where
  | red
  | green
  | blue

class MyCls (alpha : Type) where
  val : alpha

structure MyRec where
  fooField : Nat
  barField : Nat

def MyRec.bump (r : MyRec) : Nat := r.fooField + 1

end AppHelper
"""

BASE_SRC = """\
import Init
import App.Helper

open AppHelper

def earlierStub := futureSecret

def realizedBase : Nat → Nat
  | 0 => 1
  | n + 1 => realizedBase n + 1
def probeRealizedEarlier := realizedBase.eq_

def probeIdPrefix : Nat := Nat.ad
def probeDangling : Nat := Nat.
def probeDotMethod (xs : List Nat) := xs.
def probeDotId : Option Nat := .s
def probeStructField : MyRec := { fo }
def probeBroadId := fo
def probeRootAlias1 := monadL
def probeRootAlias2 := forI
def probeImportedMeta := AppHelper.
def probeCustomDot (r : MyRec) := r.

def futureSecretDecl : Nat := 42
def laterUse := futureSecret
theorem realizeLater : realizedBase 0 = 1 := by simp [realizedBase]
"""


def pos_after(text: str, needle: str) -> dict:
    idx = text.index(needle)
    end = idx + len(needle)
    prefix = text[:end]
    line = prefix.count("\n")
    last_nl = prefix.rfind("\n")
    col = end if last_nl < 0 else end - last_nl - 1
    return {"line": line, "character": col}


def items_map(resp: dict) -> tuple[bool | None, dict[str, tuple[int | None, tuple[int, ...]]]]:
    assert "error" not in resp, resp
    res = resp.get("result")
    assert isinstance(res, dict), resp
    is_inc = res.get("isIncomplete")
    out: dict[str, tuple[int | None, tuple[int, ...]]] = {}
    for it in res.get("items") or []:
        label = it["label"]
        kind = it.get("kind")
        tags = tuple(sorted(it.get("tags") or []))
        if label not in out:
            out[label] = (kind, tags)
    return is_inc, out


def collect_for(cmd: list[str], extra_env: dict[str, str] | None = None) -> dict:
    client = LspClient(cmd, project_dir, env=extra_env)
    client.start()
    try:
        client.initialize()
        client.did_open(main_uri, BASE_SRC, version=1)
        client.wait_for_diagnostics(main_uri, 1)

        out = {}
        probes = [
            ("snapshot_earlier", "earlierStub := futureSecret"),
            ("realized_earlier", "probeRealizedEarlier := realizedBase.eq_"),
            ("snapshot_later", "laterUse := futureSecret"),
            ("id_prefix", "Nat.ad"),
            ("dangling_dot", "Nat."),
            ("dot_method", "xs."),
            ("dot_id", ":= .s"),
            ("struct_field", "{ fo"),
            ("broad_id", "probeBroadId := fo"),
            ("root_alias_monad", "monadL"),
            ("root_alias_forin", "forI"),
            ("imported_meta", "AppHelper."),
            ("custom_dot", ":= r."),
        ]
        for name, needle in probes:
            pos = pos_after(BASE_SRC, needle)
            resp = client.request(
                "textDocument/completion",
                {"textDocument": {"uri": main_uri}, "position": pos},
            )
            out[name] = items_map(resp)
            # Exercise completionItem/resolve on one item when present.
            items = (resp.get("result") or {}).get("items") or []
            if name == "id_prefix":
                add_item = next(it for it in items if it["label"] == "add")
                resolved = client.request("completionItem/resolve", add_item)
                assert "error" not in resolved, resolved
                out["resolve_add_detail"] = (resolved.get("result") or {}).get("detail")
            if name == "realized_earlier":
                eq_item = next((it for it in items if it["label"] == "eq_1"), None)
                if eq_item is not None:
                    resolved = client.request("completionItem/resolve", eq_item)
                    assert "error" not in resolved, resolved
                    out["resolve_realized_eq1"] = (resolved.get("result") or {}).get("detail")
                else:
                    out["resolve_realized_eq1"] = None

        # Hover on `realizedBase` inside the earlier command after `realizeLater` realized `realizedBase.eq_1`.
        hov_pos = pos_after(BASE_SRC, "def realizedB")
        hov = client.request("textDocument/hover", {"textDocument": {"uri": main_uri}, "position": hov_pos})
        assert "error" not in hov, hov
        out["hover_realized_base"] = ((hov.get("result") or {}).get("contents") or {}).get("value")

        # Repeat `imported_meta` to exercise cached `kind_overrides` on `aliasedFn`.
        pos_meta = pos_after(BASE_SRC, "AppHelper.")
        resp_meta2 = client.request(
            "textDocument/completion",
            {"textDocument": {"uri": main_uri}, "position": pos_meta},
        )
        out["imported_meta_cached"] = items_map(resp_meta2)

        # Import completion probes (header edits that fail import resolution while typing).
        import_cases = [
            ("import_partial", "import Init.Data.Li\ndef x := 1\n", "import Init.Data.Li"),
            ("import_trailing_dot", "import Init.Data.\ndef x := 1\n", "import Init.Data."),
            ("import_space", "import Init\nimport \ndef x := 1\n", "import \n"),
            ("import_blank_line", "import Init\n\ndef x := 1\n", "import Init\n"),
            ("import_def_same_line", "import def\n", "import "),
            ("import_lemma_next_line", "import \nlemma x := 1\n", "import "),
        ]
        ver = 2
        for cname, src, needle in import_cases:
            client.did_change(main_uri, ver, [{"text": src}])
            client.wait_for_diagnostics(main_uri, ver)
            if cname == "import_space":
                pos = {"line": 1, "character": 7}
            elif cname == "import_blank_line":
                pos = {"line": 1, "character": 0}
            elif cname in ("import_def_same_line", "import_lemma_next_line"):
                pos = {"line": 0, "character": 7}
            else:
                pos = pos_after(src, needle)
            resp = client.request(
                "textDocument/completion",
                {"textDocument": {"uri": main_uri}, "position": pos},
            )
            is_inc, imap = items_map(resp)
            items = (resp.get("result") or {}).get("items") or []
            out[cname] = (is_inc, sorted(imap.keys()), items[0].get("data") if items else None)
            if cname == "import_partial" and items:
                resolved = client.request("completionItem/resolve", items[0])
                assert "error" not in resolved, resolved
                out["import_resolve_label"] = (resolved.get("result") or {}).get("label")
            ver += 1

        client.did_close(main_uri)
        assert client.shutdown_and_exit() == 0
        return out
    finally:
        client.close()


helper.parent.mkdir(parents=True, exist_ok=True)
helper.write_text(HELPER_SRC)
main_file.write_text(BASE_SRC)

stock_env = {k: v for k, v in os.environ.items() if not k.startswith("LEAP_")}
stock_res = collect_for([stock_lake, "serve", "--", str(project_dir)], extra_env=stock_env)
leap_res = collect_for([leap_bin, "serve"])

# 1. Exact parity on body completions (labels, kinds, and deprecated tags).
for key in [
    "snapshot_earlier",
    "realized_earlier",
    "snapshot_later",
    "id_prefix",
    "dangling_dot",
    "dot_method",
    "dot_id",
    "struct_field",
    "broad_id",
    "root_alias_monad",
    "root_alias_forin",
    "imported_meta",
    "imported_meta_cached",
    "custom_dot",
]:
    s_inc, s_map = stock_res[key]
    l_inc, l_map = leap_res[key]
    assert s_inc == l_inc, f"{key}: isIncomplete stock={s_inc} leap={l_inc}"
    only_stock = sorted(set(s_map) - set(l_map))
    only_leap = sorted(set(l_map) - set(s_map))
    assert not only_stock and not only_leap, (
        f"{key}: label mismatch only_stock={only_stock[:20]} only_leap={only_leap[:20]}"
    )
    meta_diffs = {k: (s_map[k], l_map[k]) for k in s_map if s_map[k] != l_map[k]}
    assert not meta_diffs, f"{key}: kind/tag mismatch {list(meta_diffs.items())[:20]}"

# Verify concrete assertions so a shared empty response cannot slip past.
assert "futureSecretDecl" not in leap_res["snapshot_earlier"][1]
assert "futureSecretDecl" in leap_res["snapshot_later"][1]
assert "monadLift" in leap_res["root_alias_monad"][1]
assert "forIn" in leap_res["root_alias_forin"][1]
assert "fooField" in leap_res["struct_field"][1]
assert leap_res["imported_meta"][1]["aliasedFn"] == (3, ())
assert leap_res["imported_meta"][1]["legacyFn"] == (21, (1,))
assert leap_res["imported_meta"][1]["MyColor"] == (13, ())
assert leap_res["imported_meta"][1]["MyCls"] == (7, ())
assert leap_res["imported_meta"][1]["MyRec"] == (22, ())
assert leap_res["custom_dot"][1]["bump"] == (3, ())
assert leap_res["resolve_add_detail"] == stock_res["resolve_add_detail"]
assert leap_res["resolve_realized_eq1"] == stock_res["resolve_realized_eq1"]
assert leap_res["hover_realized_base"] == stock_res["hover_realized_base"]
assert leap_res["hover_realized_base"] is not None

# 2. Import completion parity against stock.
for cname in ["import_partial", "import_trailing_dot"]:
    s_inc, s_labels, s_data = stock_res[cname]
    l_inc, l_labels, l_data = leap_res[cname]
    assert l_inc is False and s_inc is False, f"{cname}: isIncomplete stock={s_inc} leap={l_inc}"
    assert s_labels == l_labels, (
        f"{cname}: only_stock={sorted(set(s_labels) - set(l_labels))[:10]} "
        f"only_leap={sorted(set(l_labels) - set(s_labels))[:10]}"
    )
    assert l_data == s_data, f"{cname}: data stock={s_data} leap={l_data}"

assert leap_res["import_resolve_label"] is not None
assert leap_res["import_space"][0] is False
assert "Init.Data.List.Basic" in leap_res["import_space"][1]
assert "App.Helper" in leap_res["import_space"][1]
assert leap_res["import_blank_line"][0] is False
assert "import Init.Data.List.Basic" in leap_res["import_blank_line"][1]
assert "import App.Helper" in leap_res["import_blank_line"][1]
assert leap_res["import_def_same_line"][0] is False
assert "Init.Data.List.Basic" in leap_res["import_def_same_line"][1]
assert leap_res["import_lemma_next_line"][1] == stock_res["import_lemma_next_line"][1]
assert "import Init.Data.List.Basic" in leap_res["import_lemma_next_line"][1]
assert "Init.Data.List.Basic" not in leap_res["import_lemma_next_line"][1]
