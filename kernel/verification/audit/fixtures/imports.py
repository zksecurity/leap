"""Dropping an import from the root must expose its module, even with a commented import."""
from pathlib import Path
import subprocess
import sys
import tempfile

checker = Path(__file__).resolve().parents[1] / "check-imports.py"
with tempfile.TemporaryDirectory() as tmp:
    repo = Path(tmp)
    root = repo / "kernel/verification/refinement"
    lib = root / "layered"
    (lib / "Layered").mkdir(parents=True)
    (root / "lakefile.toml").write_text(
        'defaultTargets = ["Layered"]\n[[lean_lib]]\nname = "Layered"\nsrcDir = "layered"\n'
    )
    exclusions = repo / "kernel/verification/audit/root-exclusions.tsv"
    exclusions.parent.mkdir()
    exclusions.write_text("module\treason\tbuild_or_check\n")
    (lib / "Layered/Fresh.lean").write_text("module\n")
    umbrella = lib / "Layered.lean"
    comment = "/- /- nested -/\nimport Layered.Fresh\n-/\n"
    subprocess.run(["git", "init", "-q"], cwd=repo, check=True)

    def verify(expected, *args):
        subprocess.run(["git", "add", "."], cwd=repo, check=True)
        tree = subprocess.check_output(["git", "write-tree"], cwd=repo, text=True).strip()
        result = subprocess.run([sys.executable, "-I", str(checker), tree, *args], cwd=repo,
                                capture_output=True, text=True)
        if expected is None:
            result.check_returncode()
        elif result.returncode != 1 or expected not in result.stderr.splitlines():
            raise SystemExit(f"expected {expected!r}, got {result.returncode}: {result.stderr}")

    umbrella.write_text(comment + "module\npublic meta import all Layered.Fresh\n")
    (lib / "Layered/Fresh.lean").write_text("-- module\n/- module -/\n")
    verify("module imports a non-module: Layered -> Layered.Fresh")
    (lib / "Layered/Fresh.lean").write_text(comment + "module\n")
    verify(None)
    output = repo / "lib/lean"
    output.mkdir(parents=True)
    (output / "Layered.olean").touch()
    verify("missing build output: Layered.Fresh", "--oleans", output)
    (output / "Layered").mkdir()
    (output / "Layered/Fresh.olean").touch()
    verify(None, "--oleans", output)
    umbrella.write_text(comment)
    verify("unreached without exclusion: Layered.Fresh")
    with exclusions.open("a") as out:
        out.write("Layered.Fresh\tfixture\tmanual\n")
    verify(None)
    umbrella.write_text("import Layered.Fresh\n")
    verify("exclusion now reached: Layered.Fresh")
    umbrella.write_text(comment)
    (lib / "Layered/Fresh.lean").unlink()
    verify("excluded module absent from tree: Layered.Fresh")
