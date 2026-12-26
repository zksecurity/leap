"""Differential LSP test for tactic binders (`obtain`, `rcases`, `rintro`, `cases h : e`, `induction`)."""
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

theorem testObtain (p : (Nat × Nat) × Bool) : p.1.1 + p.1.2 = p.1.1 + p.1.2 := by
  obtain ⟨⟨leftVal, rightVal⟩, flagVal⟩ := p
  have _ := flagVal
  exact Nat.add_comm leftVal rightVal ▸ Nat.add_comm rightVal leftVal

theorem testRCasesNamed (x : Nat) : x = x := by
  rcases hEq : x + 0 with _ | succVal
  · rfl
  · have _ := hEq
    have _ := succVal
    rfl

theorem testRIntro : (Nat × Nat) → Nat := by
  rintro ⟨uVal, vVal⟩
  exact uVal + vVal

theorem testCasesNamed (o : Option Nat) : o = o := by
  cases hOpt : o with
  | none =>
    have _ := hOpt
    rfl
  | some innerVal =>
    have _ := hOpt
    have _ := innerVal
    rfl

theorem testInductionGen (n acc : Nat) : n + acc = n + acc := by
  induction n generalizing acc with
  | zero =>
    have _ := acc
    rfl
  | succ k ih =>
    have _ := ih (acc + 1)
    have _ := k
    rfl

theorem testAnonTargetAndRefs (o : Option Nat) : o = o := by
  cases _ : o with
  | none => rfl
  | some _ => rfl

theorem testTypedPatterns : Nat → Nat → Nat := by
  rintro (aVal bVal : Nat)
  obtain typedVal : Nat := aVal + bVal
  exact typedVal

theorem testRCasesNoWith (o : Option Nat) : o = o := by
  rcases o <;> rfl

set_option linter.unusedVariables true in
theorem testShowMultiGoal :
    (∀ y : Nat, True) ∧ (∀ y : Bool, True) ∧ (∀ y : String, y = y) := by
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩
  show y = y
  · rfl
  · trivial
  · trivial
"""


def pos_of(text: str, needle: str, offset: int = 0) -> dict:
    idx = text.index(needle) + offset
    prefix = text[:idx]
    line = prefix.count("\n")
    last_nl = prefix.rfind("\n")
    col = idx if last_nl < 0 else idx - last_nl - 1
    return {"line": line, "character": col}


def sort_locs(val):
    if not isinstance(val, list):
        return val
    return sorted(val, key=lambda x: (
        x.get("uri", x.get("targetUri", "")),
        (x.get("range") or x.get("targetSelectionRange") or {}).get("start", {}).get("line", 0),
        (x.get("range") or x.get("targetSelectionRange") or {}).get("start", {}).get("character", 0),
    ))


def norm_rename(val):
    if not isinstance(val, dict):
        return val
    changes = val.get("changes") or {}
    out = {}
    for u, edits in changes.items():
        out[u] = sorted(
            [(e["range"]["start"]["line"], e["range"]["start"]["character"],
              e["range"]["end"]["line"], e["range"]["end"]["character"], e["newText"]) for e in edits]
        )
    return out


def norm_diags(diags):
    out = []
    for d in diags:
        sev = d.get("severity")
        if sev not in (1, 2):
            continue
        r = d["range"]
        out.append((
            r["start"]["line"], r["start"]["character"],
            r["end"]["line"], r["end"]["character"],
            sev, d.get("message", "").strip(),
        ))
    return sorted(out)


def collect(cmd: list[str], extra_env: dict[str, str] | None = None) -> dict:
    client = LspClient(cmd, project_dir, env=extra_env)
    client.start()
    try:
        client.initialize()
        client.did_open(main_uri, SRC, version=1)
        client.wait_for_diagnostics(main_uri, 1)
        client.request("$/lean/waitForILeans", {"uri": main_uri, "version": 1})

        out = {}
        out["diagnostics"] = norm_diags(client.diagnostics.get(main_uri))
        sem = client.request("textDocument/semanticTokens/full", {"textDocument": {"uri": main_uri}})
        assert "error" not in sem, sem
        out["semanticTokens"] = sem["result"]["data"]

        probes = [
            ("obtain_binder_left", "leftVal, rightVal", 1),
            ("obtain_use_left", "Nat.add_comm leftVal", len("Nat.add_comm ") + 1),
            ("obtain_binder_flag", "flagVal⟩", 1),
            ("obtain_use_flag", "have _ := flagVal", len("have _ := ") + 1),
            ("rcases_hEq_binder", "hEq : x + 0", 1),
            ("rcases_hEq_use", "have _ := hEq", len("have _ := ") + 1),
            ("rcases_succVal_use", "have _ := succVal", len("have _ := ") + 1),
            ("rintro_uVal_binder", "uVal, vVal", 1),
            ("rintro_uVal_use", "exact uVal + vVal", len("exact ") + 1),
            ("cases_hOpt_binder", "hOpt : o with", 1),
            ("cases_hOpt_use_none", "have _ := hOpt\n    rfl", len("have _ := ") + 1),
            ("cases_hOpt_use_some", "have _ := hOpt\n    have _ := innerVal", len("have _ := ") + 1),
            ("cases_innerVal_use", "have _ := innerVal", len("have _ := ") + 1),
            ("ind_acc_binder", "n acc : Nat", 3),
            ("ind_acc_use_zero", "have _ := acc", len("have _ := ") + 1),
            ("ind_acc_use_succ", "ih (acc + 1)", 5),
            ("cases_anon_hole", "cases _ : o", len("cases ")),
            ("rintro_typed_a", "aVal bVal : Nat", 1),
            ("obtain_typed_val", "obtain typedVal : Nat", len("obtain ") + 1),
            ("obtain_kw", "obtain typedVal : Nat", 2),
            ("rcases_no_with_kw", "rcases o <;>", 2),
            ("show_y_use", "show y = y", len("show ")),
            ("show_y_goal2_binder", "fun y => ?_⟩", len("fun ")),
        ]
        for name, needle, off in probes:
            pos = pos_of(SRC, needle, off)
            base = {"textDocument": {"uri": main_uri}, "position": pos}
            p = {}
            for m in ("definition", "declaration", "documentHighlight"):
                r = client.request(f"textDocument/{m}", base)
                assert "error" not in r, (name, m, r)
                p[m] = sort_locs(r["result"])
            hov = client.request("textDocument/hover", base)
            assert "error" not in hov, (name, "hover", hov)
            hres = hov["result"]
            p["hover_present"] = hres is not None
            p["hover_range"] = hres.get("range") if isinstance(hres, dict) else None
            p["hover_value"] = (hres.get("contents") or {}).get("value") if isinstance(hres, dict) else None
            refs = client.request("textDocument/references", {**base, "context": {"includeDeclaration": True}})
            assert "error" not in refs, (name, refs)
            p["references"] = sort_locs(refs["result"])
            pr = client.request("textDocument/prepareRename", base)
            assert "error" not in pr, (name, pr)
            p["prepareRename"] = pr["result"]
            rn = client.request("textDocument/rename", {**base, "newName": "renamedVar"})
            assert "error" not in rn, (name, rn)
            p["rename"] = norm_rename(rn["result"])
            out[name] = p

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

assert leap_res["semanticTokens"] == stock_res["semanticTokens"], (
    f"semanticTokens differ: len stock={len(stock_res['semanticTokens'])} leap={len(leap_res['semanticTokens'])}"
)

for name in stock_res:
    if name == "semanticTokens":
        continue
    assert leap_res[name] == stock_res[name], (
        f"{name} differs:\nstock={stock_res[name]}\nleap={leap_res[name]}"
    )

# Non-empty sanity assertions.
assert len(leap_res["obtain_binder_left"]["references"]) >= 2
assert len(leap_res["cases_hOpt_binder"]["references"]) >= 3
assert len(leap_res["rcases_hEq_binder"]["references"]) >= 2
assert len(leap_res["ind_acc_binder"]["references"]) >= 4
assert leap_res["cases_anon_hole"]["hover_present"]
assert leap_res["rintro_typed_a"]["hover_present"]
assert leap_res["obtain_typed_val"]["hover_present"]
show_warnings = [d for d in leap_res["diagnostics"] if d[4] == 2]
assert len(show_warnings) == 2, f"expected 2 unused-variable warnings: {show_warnings}"
assert all("Variable name `y` is not explicitly referenced" in d[5] for d in show_warnings), show_warnings
assert "String" in (leap_res["show_y_use"]["hover_value"] or ""), leap_res["show_y_use"]
assert len(leap_res["show_y_goal2_binder"]["references"]) == 3, leap_res["show_y_goal2_binder"]
