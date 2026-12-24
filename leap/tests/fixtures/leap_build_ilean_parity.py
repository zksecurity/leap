"""Differential LSP test verifying `.ilean` v6 files emitted by `leap build` match stock `lake build`
across fresh builds, edits, cache-hit restores, path dependencies, and failed builds."""
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

leap_bin, stock_lake, root_str = sys.argv[1:]
root = Path(root_str)
stock_ws = root / "stock" / "app"
leap_ws = root / "leap" / "app"


def pos_of(text: str, needle: str, offset: int = 0) -> dict:
    idx = text.index(needle) + offset
    prefix = text[:idx]
    line = prefix.count("\n")
    last_nl = prefix.rfind("\n")
    return {"line": line, "character": idx if last_nl < 0 else idx - last_nl - 1}


def sort_locs(val, ws: Path):
    base = ws.resolve().as_uri()
    parent = ws.parent.resolve().as_uri()
    out = []
    for x in (val or []):
        uri = x["uri"]
        if uri.startswith(base):
            rel = "WS" + uri[len(base):]
        elif uri.startswith(parent):
            rel = "ROOT" + uri[len(parent):]
        else:
            rel = uri
        out.append((
            rel,
            x["range"]["start"]["line"], x["range"]["start"]["character"],
            x["range"]["end"]["line"], x["range"]["end"]["character"],
        ))
    return sorted(out)


def norm_rename(val, ws: Path):
    base = ws.resolve().as_uri()
    parent = ws.parent.resolve().as_uri()
    changes = (val or {}).get("changes") or {}
    out = {}
    for u, edits in changes.items():
        if u.startswith(base):
            rel = "WS" + u[len(base):]
        elif u.startswith(parent):
            rel = "ROOT" + u[len(parent):]
        else:
            rel = u
        out[rel] = sorted([
            (e["range"]["start"]["line"], e["range"]["start"]["character"],
             e["range"]["end"]["line"], e["range"]["end"]["character"], e["newText"])
            for e in edits
        ])
    return out


def norm_ilean(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    assert data["version"] == 6, data
    refs = {}
    raw = data.get("references", [])
    assert len(raw) % 2 == 0, f"odd references in {path}"
    for i in range(0, len(raw), 2):
        ident, info = raw[i], raw[i + 1]
        if ident[0] != 0:
            continue
        key = (ident[1], ident[2])
        refs[key] = {
            "definition": info.get("definition"),
            "usages": sorted(info.get("usages") or []),
        }
    return {
        "version": data["version"],
        "module": data["module"],
        "directImports": data.get("directImports", []),
        "references": refs,
        "decls": data.get("decls", {}),
    }


def query_lsp(cmd: list[str], ws: Path, main_src: str, extra_env: dict[str, str] | None = None) -> dict:
    main_file = ws / "App" / "Main.lean"
    main_uri = main_file.resolve().as_uri()
    client = LspClient(cmd, ws, env=extra_env)
    client.start()
    try:
        client.initialize()
        client.did_open(main_uri, main_src, version=1)
        client.wait_for_diagnostics(main_uri, 1)
        client.request("$/lean/waitForILeans", {"uri": main_uri, "version": 1})

        out = {}
        # 1. workspace/symbol finds unopened workspace AND path-dependency symbols.
        for q in ["unopenedCaller", "pkgHelper"]:
            ws_res = client.request("workspace/symbol", {"query": q})
            assert "error" not in ws_res, ws_res
            out[f"ws_{q}"] = sorted(
                (s["name"], s["location"]["range"]["start"]["line"], s["location"]["range"]["start"]["character"])
                for s in (ws_res.get("result") or [])
                if q in s["name"]
            )

        # 2. Cross-file references & rename on unopened workspace module (`App.Dep`).
        pos_dep = pos_of(main_src, "unopenedHelperVal", 2)
        refs_dep = client.request(
            "textDocument/references",
            {"textDocument": {"uri": main_uri}, "position": pos_dep, "context": {"includeDeclaration": True}},
        )
        assert "error" not in refs_dep, refs_dep
        out["refs_dep"] = sort_locs(refs_dep.get("result"), ws)

        rn_dep = client.request(
            "textDocument/rename",
            {"textDocument": {"uri": main_uri}, "position": pos_dep, "newName": "renamedHelperVal"},
        )
        assert "error" not in rn_dep, rn_dep
        out["rename_dep"] = norm_rename(rn_dep.get("result"), ws)

        # 3. Cross-file references on unopened path-dependency module (`DepPkg.Lib`).
        pos_pkg = pos_of(main_src, "pkgHelper", 2)
        refs_pkg = client.request(
            "textDocument/references",
            {"textDocument": {"uri": main_uri}, "position": pos_pkg, "context": {"includeDeclaration": True}},
        )
        assert "error" not in refs_pkg, refs_pkg
        out["refs_pkg"] = sort_locs(refs_pkg.get("result"), ws)

        # 4. Call hierarchy incomingCalls across unopened `App.Dep` and `App.Main`.
        ch = client.request(
            "textDocument/prepareCallHierarchy",
            {"textDocument": {"uri": main_uri}, "position": pos_dep},
        )
        assert "error" not in ch, ch
        items = ch.get("result") or []
        out["ch_prepare"] = [(it["name"], it["range"]) for it in items]
        if items:
            inc = client.request("callHierarchy/incomingCalls", {"item": items[0]})
            assert "error" not in inc, inc
            out["ch_incoming"] = sorted(
                (c["from"]["name"], len(c["fromRanges"]))
                for c in (inc.get("result") or [])
            )
        client.did_close(main_uri)
        assert client.shutdown_and_exit() == 0
        return out
    finally:
        client.close()


def compare_ilean_files(label: str):
    errors = []
    for rel in [
        Path("app/.lake/build/lib/lean/App/Dep.ilean"),
        Path("app/.lake/build/lib/lean/App/ModBase.ilean"),
        Path("app/.lake/build/lib/lean/App/Mod.ilean"),
        Path("app/.lake/build/lib/lean/App/Main.ilean"),
        Path("deppkg/custom_build/lib/lean/DepPkg/Lib.ilean"),
    ]:
        s_path = root / "stock" / rel
        l_path = root / "leap" / rel
        assert s_path.is_file(), f"{label}: missing stock ilean {s_path}"
        assert l_path.is_file(), f"{label}: missing leap ilean {l_path}"
        assert l_path.stat().st_nlink == 1, f"{label}: leap ilean must not be hard-linked ({l_path})"
        s_bytes = s_path.read_bytes()
        l_bytes = l_path.read_bytes()
        if s_bytes != l_bytes:
            s_norm = norm_ilean(s_path)
            l_norm = norm_ilean(l_path)
            if s_norm != l_norm:
                errors.append(f"{label}: ilean semantic mismatch for {rel}\nstock={s_norm}\nleap={l_norm}")
            else:
                errors.append(
                    f"{label}: ilean byte mismatch (semantically equal) for {rel}\n"
                    f"stock={s_bytes.decode('utf-8')}\nleap={l_bytes.decode('utf-8')}"
                )
    assert not errors, "\n\n".join(errors)


main_src = (leap_ws / "App" / "Main.lean").read_text(encoding="utf-8")

# 1. Fresh build `.ilean` files (byte-for-byte!) and LSP responses match stock `lake build` + `lake serve`.
compare_ilean_files("fresh")
# Ensure no stray `.lake/build/lib/lean/DepPkg/Lib.ilean` was written outside `buildDir = "custom_build"`.
assert not (root / "leap" / "deppkg" / ".lake/build/lib/lean/DepPkg/Lib.ilean").exists(), \
    "custom buildDir dependency .ilean must not be written to fallback .lake/build/lib/lean"

stock_out = query_lsp([stock_lake, "serve"], stock_ws, main_src)
leap_out = query_lsp([leap_bin, "serve"], leap_ws, main_src)
assert stock_out == leap_out, f"fresh LSP mismatch:\nstock={stock_out}\nleap={leap_out}"
assert any("unopenedCaller" in x[0] for x in leap_out["ws_unopenedCaller"]), leap_out
assert any("pkgHelper" in x[0] for x in leap_out["ws_pkgHelper"]), leap_out
assert len(leap_out["refs_dep"]) >= 8, leap_out["refs_dep"]
assert len(leap_out["refs_pkg"]) >= 4, leap_out["refs_pkg"]

# 2. Edit `App/Dep.lean`, rebuild both, verify updated `.ilean` and LSP parity, and verify untouched dep `.ilean`
#    was not rewritten on disk.
dep_ilean_pkg = root / "leap" / "deppkg" / "custom_build/lib/lean/DepPkg/Lib.ilean"
pkg_stat_before = (dep_ilean_pkg.stat().st_ino, dep_ilean_pkg.stat().st_mtime_ns)

dep_v2 = """\
import DepPkg.Lib

namespace IleanTest

-- shifted line numbers and added helper
def unopenedHelperVal (n : Nat) : Nat := DepPkg.pkgHelper n + 10
def unopenedCaller (n : Nat) : Nat := unopenedHelperVal n + 1
def unopenedSecond (n : Nat) : Nat := unopenedHelperVal n + 2
end IleanTest
"""
for ws in (stock_ws, leap_ws):
    (ws / "App" / "Dep.lean").write_text(dep_v2, encoding="utf-8")

subprocess.run([stock_lake, "build"], cwd=stock_ws, check=True)
subprocess.run([leap_bin, "build", "--offline", "--no-olean"], cwd=leap_ws, check=True)

pkg_stat_after = (dep_ilean_pkg.stat().st_ino, dep_ilean_pkg.stat().st_mtime_ns)
assert pkg_stat_before == pkg_stat_after, "untouched dependency .ilean was needlessly rewritten"
compare_ilean_files("after_edit")

stock_out2 = query_lsp([stock_lake, "serve"], stock_ws, main_src)
leap_out2 = query_lsp([leap_bin, "serve"], leap_ws, main_src)
assert stock_out2 == leap_out2, f"after-edit LSP mismatch:\nstock={stock_out2}\nleap={leap_out2}"
assert len(leap_out2["refs_dep"]) == 4, leap_out2["refs_dep"]

# 3. Delete build dirs in both workspace and path dependency, re-run `leap build` (cache hits), and verify
#    `.ilean` files are materialized back from artifact `Section::Ilean` as normal writable files.
shutil.rmtree(leap_ws / ".lake" / "build")
shutil.rmtree(root / "leap" / "deppkg" / "custom_build")
subprocess.run([leap_bin, "build", "--offline", "--no-olean"], cwd=leap_ws, check=True)
compare_ilean_files("cache_restore_memo")

# Also drop `dependency-set` memo to exercise fresh-checkout dependency materialization from `UserCache`.
shutil.rmtree(root / "leap" / "deppkg" / "custom_build")
for name in ("dependency-set.json", "dependency-set.bin"):
    p = leap_ws / ".lake" / "leap" / name
    if p.exists():
        p.unlink()
subprocess.run([leap_bin, "build", "--offline", "--no-olean"], cwd=leap_ws, check=True)
compare_ilean_files("cache_restore_no_memo")

# 4. A failed rebuild must remove any stale `.ilean` for the failing module (matching stock `clearOutputArtifacts`).
main_ilean = leap_ws / ".lake/build/lib/lean/App/Main.ilean"
assert main_ilean.is_file(), "precondition: Main.ilean must exist before failing rebuild"
(leap_ws / "App" / "Main.lean").write_text("import App.Dep\ndef broken : Nat := \"not a nat\"\n", encoding="utf-8")
res = subprocess.run([leap_bin, "build", "--offline", "--no-olean"], cwd=leap_ws)
assert res.returncode != 0, "broken module should fail leap build"
assert not main_ilean.exists(), "failed rebuild must remove stale .ilean"

print("leap_build_ilean_parity: PASS")
