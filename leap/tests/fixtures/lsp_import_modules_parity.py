"""Differential LSP test for `Lean.importModules` on unimported workspace modules (#719):
1. Cold unbuilt target `Extra` (no `Extra.*` built yet): exact `unknown module prefix 'Extra'` parity.
2. Unbuilt submodule `Extra.Missing` after building `Extra.Present` (leap with `--no-olean`): exact
   `object file '<PROJ>/.lake/build/lib/lean/Extra/Missing.olean' of module Extra.Missing does not exist` parity.
3. Built sibling `Extra`: `importModules #[{ module := `Extra }]` loads `Extra` (`secret == 111`) in both servers.
4. Edited un-rebuilt `Extra.lean`: both servers still load prior `Extra` (`secret == 111`).
5. Built self-import: after building `Reader`, opening `Reader.lean` calling `importModules #[{ module := `Reader }]`
   loads `Reader`'s own previously built artifact (`readerVal == 55`) in both servers.
"""
import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

leap_bin, stock_lake, stock_project, leap_project = sys.argv[1:]
stock_dir = Path(stock_project).resolve()
leap_dir = Path(leap_project).resolve()
stock_env = {k: v for k, v in os.environ.items() if not k.startswith("LEAP_")}


def run_build(cmd: list[str], cwd: Path, env: dict[str, str] | None = None) -> None:
    res = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"command {cmd} failed in {cwd}:\nstdout:\n{res.stdout}\nstderr:\n{res.stderr}")


def normalize_diags(diags: list[dict], project_dir: Path) -> list[tuple]:
    out = []
    for d in diags:
        msg = d.get("message", "").replace(str(project_dir), "<PROJ>")
        out.append((d.get("severity"), msg))
    return out


def check_text(cmd: list[str], project_dir: Path, text: str, env: dict[str, str] | None = None) -> list[tuple]:
    reader = project_dir / "Reader.lean"
    uri = reader.resolve().as_uri()
    client = LspClient(cmd, project_dir, env=env)
    client.start()
    try:
        client.initialize(project_dir.as_uri())
        client.notify(
            "textDocument/didOpen",
            {
                "textDocument": {
                    "uri": uri,
                    "languageId": "lean4",
                    "version": 1,
                    "text": text,
                },
            },
        )
        client.wait_for_diagnostics(uri, 1)
        diags = normalize_diags(client.diagnostics.get(uri), project_dir)
        client.did_close(uri)
        assert client.shutdown_and_exit() == 0
        return diags
    finally:
        client.close()


def assert_parity(label: str, text: str, expect_errors: bool) -> list[tuple]:
    stock = check_text([stock_lake, "serve", "--", str(stock_dir)], stock_dir, text, env=stock_env)
    leap = check_text([leap_bin, "serve"], leap_dir, text)
    if stock != leap:
        raise AssertionError(f"{label}: diagnostic mismatch\nstock: {stock!r}\nleap:  {leap!r}")
    has_err = any(sev == 1 for sev, _ in leap)
    if has_err != expect_errors:
        raise AssertionError(f"{label}: expected has_err={expect_errors}, got {leap!r}")
    return leap


READ_EXTRA = """import Lean
open Lean in
run_meta do
  let env ← importModules #[{ module := `Extra }] {}
  match env.find? `secret with
  | some (.defnInfo d) =>
    let val ← (Meta.whnf d.value).run' {} {} |>.run' { fileName := "", fileMap := default } { env }
    let some n := val.rawNatLit? | throwError "expected nat literal, got {val}"
    unless n == 111 do throwError "expected 111, got {n}"
  | _ => throwError "missing secret"
"""

READ_EXTRA_MISSING = """import Lean
open Lean in
run_meta do
  let _ ← importModules #[{ module := `Extra.Missing }] {}
"""

READ_SELF = """import Lean
open Lean in
run_meta do
  let env ← importModules #[{ module := `Reader }] {}
  match env.find? `readerVal with
  | some (.defnInfo d) =>
    let val ← (Meta.whnf d.value).run' {} {} |>.run' { fileName := "", fileMap := default } { env }
    let some n := val.rawNatLit? | throwError "expected nat literal, got {val}"
    unless n == 55 do throwError "expected 55, got {n}"
  | _ => throwError "missing readerVal"
"""

# 1. Cold workspace: neither Extra nor Extra.* built yet.
diags1 = assert_parity("cold_extra", READ_EXTRA, expect_errors=True)
assert any("unknown module prefix 'Extra'" in m for _, m in diags1), f"unexpected cold_extra: {diags1}"

# 2. Build Extra.Present only (leap with --no-olean so no .olean dir exists on disk).
run_build([stock_lake, "build", "Extra.Present"], stock_dir, env=stock_env)
run_build([leap_bin, "build", "--no-olean", "Extra.Present"], leap_dir)
assert not (leap_dir / ".lake/build/lib/lean/Extra").exists(), "leap --no-olean must not create Extra/"
diags2 = assert_parity("missing_under_built_root", READ_EXTRA_MISSING, expect_errors=True)
expected_obj = "object file '<PROJ>/.lake/build/lib/lean/Extra/Missing.olean' of module Extra.Missing does not exist"
assert any(expected_obj in m for _, m in diags2), f"unexpected missing_under_built_root: {diags2}"

# 3. Build Extra (leap with --no-olean) and load Extra in LSP.
run_build([stock_lake, "build", "Extra"], stock_dir, env=stock_env)
run_build([leap_bin, "build", "--no-olean", "Extra"], leap_dir)
assert_parity("built_extra", READ_EXTRA, expect_errors=False)

# 4. Edit Extra.lean without rebuilding it; LSP still loads prior Extra (`secret == 111`).
for d in (stock_dir, leap_dir):
    (d / "Extra.lean").write_text("def secret : Nat := 999\n")
assert_parity("edited_unrebuilt_extra", READ_EXTRA, expect_errors=False)

# 5. Build Reader, then open Reader.lean importing itself via `importModules #[{ module := `Reader }]`.
run_build([stock_lake, "build", "Reader"], stock_dir, env=stock_env)
run_build([leap_bin, "build", "--no-olean", "Reader"], leap_dir)
assert_parity("built_self_import", READ_SELF, expect_errors=False)

print("OK: all 5 LSP importModules parity cases matched stock")
