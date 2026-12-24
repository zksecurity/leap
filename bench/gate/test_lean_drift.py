#!/usr/bin/env python3
"""Unit tests for bench/gate/lean-drift.py."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent / "lean-drift.py"


class LeanDriftTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.repo = self.root / "repo"
        self.repo.mkdir()
        self.toolchains = self.root / "toolchains"
        self.toolchains.mkdir()

        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.com")

        # Synthetic Lean 4.36 and 4.37 source trees.
        self.write_lean("v4.36.0", "Lean/Environment.lean", """
namespace Lean
structure ModuleData where
  imports : Array Name
  entries : Array Name
structure Environment where
  header : Nat
namespace Environment
def find? (x : Nat) : Nat := x + 1
private def helper (x : Nat) : Nat := x
end Environment
mutual
  def mutualA (n : Nat) : Nat := n
end
end Lean
""")
        self.write_lean("v4.37.0", "Lean/Environment.lean", """
namespace Lean
/- nested /- comment -/ ignored -/
structure ModuleData where
  imports : Array Name
  entries : Array Name
  constTrie? : Option Nat
structure Environment where
  header : Nat
namespace Environment
def find? (x : Nat) : Nat := x + 2
private def helper (x : Nat) : Nat := x + 1
def equalBudgeted (x : Nat) : Bool := true
end Environment
mutual
  def mutualA (n : Nat) : Nat := n + 1
end
end Lean
""")
        self.write_lean("v4.36.0", "Lean/Meta/SynthInstance.lean", """
namespace Lean.Meta
def synthInstanceCore? (x : Nat) : Nat := x
end Lean.Meta
""")
        self.write_lean("v4.37.0", "Lean/Meta/SynthInstance.lean", """
namespace Lean.Meta
def synthInstanceCore? (x : Nat) : Nat := x + 10
end Lean.Meta
""")
        self.write_lean("v4.36.0", "Lean/Util/SafeExponentiation.lean", """
namespace Lean
register_builtin_option exponentiation.threshold : Nat := { defValue := 256 }
end Lean
""")
        self.write_lean("v4.37.0", "Lean/Util/SafeExponentiation.lean", """
namespace Lean
register_builtin_option exponentiation.threshold : Nat := { defValue := 256 }
register_builtin_option shiftLeft.threshold : Nat := { defValue := 100 }
end Lean
""")

        # Base repo on v4.36.0.
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        self.write("leap/lean-rt/src/overrides.list", "Lean.Meta.synthInstanceCore? as SynthInstanceCore\n")
        self.write("leap/lean-rt/src/views.list", "Lean.ModuleData\n")
        self.write("bench/gate/lean-ports.tsv", "Lean/Meta/SynthInstance.lean\tleap/src/meta/xcache.rs\n")
        self.write("leap/src/elab/lean_meta/boundary.rs",
                   'fn f() { let _ = lean_rt::overrides::SynthInstanceCore; }\n'
                   'pub fn register() { rt.over("Lean.Environment.find?", x, Own::Borrow); }\n')
        self.write("leap/src/meta/xcache.rs", "pub fn cache_436() {}\n")
        self.write("leap/src/meta/mod.rs", 'pub fn opt() { let _ = "shiftLeft.threshold"; }\n')
        self.base436 = self.commit("base 4.36")

    def tearDown(self):
        self.tmp.cleanup()

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True).strip()

    def write(self, rel, text):
        p = self.repo / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)

    def write_lean(self, ver, rel, text):
        p = self.toolchains / f"leanprover--lean4---{ver}" / "src" / "lean" / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)

    def commit(self, msg):
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", msg)
        return self.git("rev-parse", "HEAD")

    def run_drift(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            cwd=self.repo, capture_output=True, text=True,
        )

    def test_ordinary_same_version_pr_is_noop_without_toolchains(self):
        self.write("leap/src/meta/xcache.rs", "pub fn cache_436_v2() {}\n")
        head = self.commit("ordinary 4.36 change")
        # Point at an empty toolchain dir: same-version check must not even look for toolchains.
        empty = self.root / "empty-toolchains"
        empty.mkdir()
        r = self.run_drift("check", self.base436, head, "--src-root", str(empty), "--no-install")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(r.stderr, "")

    def test_list_finds_overrides_views_ports_and_options(self):
        r = self.run_drift(
            "list", "v4.36.0", "v4.37.0",
            "--src-a", str(self.toolchains / "leanprover--lean4---v4.36.0/src/lean"),
            "--src-b", str(self.toolchains / "leanprover--lean4---v4.37.0/src/lean"),
        )
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("override changed Lean.Environment.find?", r.stdout)
        self.assertIn("override changed Lean.Meta.synthInstanceCore?", r.stdout)
        self.assertIn("view     changed Lean.ModuleData", r.stdout)
        self.assertIn("port     changed Lean/Meta/SynthInstance.lean", r.stdout)
        self.assertIn("option   new     shiftLeft.threshold", r.stdout)

    def test_version_bump_requires_review_and_rejects_todo(self):
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.37.0\n")
        bump = self.commit("bump to 4.37")
        r = self.run_drift("check", self.base436, bump, "--src-root", str(self.toolchains), "--no-install")
        self.assertEqual(r.returncode, 1)
        self.assertIn("UNREVIEWED", r.stderr)
        self.assertIn("Lean.ModuleData", r.stderr)

        # Writing TODO rows still fails.
        tsv = self.run_drift(
            "list", "v4.36.0", "v4.37.0", "--tsv",
            "--src-a", str(self.toolchains / "leanprover--lean4---v4.36.0/src/lean"),
            "--src-b", str(self.toolchains / "leanprover--lean4---v4.37.0/src/lean"),
        ).stdout
        self.write("bench/gate/lean-drift.tsv", tsv)
        todo_head = self.commit("add TODO rows")
        r = self.run_drift("check", self.base436, todo_head, "--src-root", str(self.toolchains), "--no-install")
        self.assertEqual(r.returncode, 1)

        # Replacing TODO with resolutions passes.
        self.write("bench/gate/lean-drift.tsv", tsv.replace("\tTODO", "\tported-4.37"))
        done_head = self.commit("resolve drift rows")
        r = self.run_drift("check", self.base436, done_head, "--src-root", str(self.toolchains), "--no-install")
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_cross_version_merge_flags_stale_code_hash_and_passes_when_unrelated(self):
        # Create a 4.37 branch from base436.
        self.git("checkout", "-q", "-b", "v437")
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.37.0\n")
        self.write("leap/src/unrelated.rs", "pub fn ok() {}\n")
        c437_1 = self.commit("4.37 unrelated change")

        # Back on main (4.36), record initial review of v4.37.0 -> v4.36.0.
        self.git("checkout", "-q", "main")
        tsv = self.run_drift(
            "list", "v4.37.0", "v4.36.0", "--tsv",
            "--src-a", str(self.toolchains / "leanprover--lean4---v4.37.0/src/lean"),
            "--src-b", str(self.toolchains / "leanprover--lean4---v4.36.0/src/lean"),
        ).stdout
        self.write("bench/gate/lean-drift.tsv", tsv.replace("\tTODO", "\tkept-4.36"))
        base_reviewed = self.commit("record 4.36 review")

        # Merge c437_1 (keeping 4.36 toolchain): unrelated file changed, so all code hashes match -> passes.
        self.git("merge", "-q", "--no-commit", "--no-ff", c437_1)
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        merge_ok = self.commit("merge unrelated 4.37 commit")
        r = self.run_drift("check", base_reviewed, merge_ok, "--src-root", str(self.toolchains), "--no-install")
        self.assertEqual(r.returncode, 0, r.stderr)

        # Now 4.37 modifies xcache.rs (a drifting port's Rust file).
        self.git("checkout", "-q", "v437")
        self.write("leap/src/meta/xcache.rs", "pub fn cache_437_relevant() {}\n")
        c437_2 = self.commit("4.37 xcache change")

        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--no-commit", "--no-ff", c437_2)
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        merge_stale = self.commit("merge 4.37 xcache without review")
        r = self.run_drift("check", merge_ok, merge_stale, "--src-root", str(self.toolchains), "--no-install")
        self.assertEqual(r.returncode, 1)
        self.assertIn("STALE", r.stderr)
        self.assertIn("Lean/Meta/SynthInstance.lean", r.stderr)

        # Updating lean-drift.tsv after reviewing fixes the check.
        tsv2 = self.run_drift(
            "list", "v4.37.0", "v4.36.0", "--tsv",
            "--src-a", str(self.toolchains / "leanprover--lean4---v4.37.0/src/lean"),
            "--src-b", str(self.toolchains / "leanprover--lean4---v4.36.0/src/lean"),
        ).stdout
        self.write("bench/gate/lean-drift.tsv", tsv2.replace("\tTODO", "\tadapted-4.36"))
        merge_fixed = self.commit("review xcache drift for 4.36")
        r = self.run_drift("check", merge_ok, merge_fixed, "--src-root", str(self.toolchains), "--no-install")
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_new_override_does_not_fall_back_to_parent_structure(self):
        # Lean.Environment.equalBudgeted is new in 4.37; must report `new`, not match `structure Environment`.
        self.write("leap/lean-rt/src/overrides.list",
                   "Lean.Meta.synthInstanceCore? as SynthInstanceCore\n"
                   "Lean.Environment.equalBudgeted as EnvEqBudget\n"
                   "_private.Lean.Environment.0.Lean.Environment.helper._redArg as EnvHelper\n"
                   "Lean.mutualA._at_.Foo.spec_0 as MutualASpec\n")
        self.commit("add new and specialized overrides")
        r = self.run_drift(
            "list", "v4.36.0", "v4.37.0",
            "--src-a", str(self.toolchains / "leanprover--lean4---v4.36.0/src/lean"),
            "--src-b", str(self.toolchains / "leanprover--lean4---v4.37.0/src/lean"),
        )
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("override new     Lean.Environment.equalBudgeted", r.stdout)
        self.assertIn("override changed _private.Lean.Environment.0.Lean.Environment.helper._redArg", r.stdout)
        self.assertIn("override changed Lean.mutualA._at_.Foo.spec_0", r.stdout)

    def test_view_user_and_generated_layout_invalidate_code_hash_and_intermediate_rc_ignored(self):
        # Add a views.rs block and a Rust consumer of views::ModuleData.
        self.write("leap/lean-rt/src/views.rs", "/// `Lean.ModuleData`\npub enum ModuleData {}\n// 5 fields\n")
        self.write("leap/src/elab/lean_meta/reader.rs", "fn r(_: views::ModuleData) {}\n")
        base = self.commit("add view layout and reader")

        # Branch bumped 4.36 -> 4.37-rc1 (merging a 4.36 commit) -> 4.37.0.
        self.git("checkout", "-q", "-b", "bump-via-rc")
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.37.0-rc1\n")
        rc1 = self.commit("bump to rc1")
        self.git("checkout", "-q", "main")
        self.write("leap/src/unrelated2.rs", "pub fn u() {}\n")
        c436 = self.commit("4.36 commit")
        self.git("checkout", "-q", "bump-via-rc")
        self.git("merge", "-q", "--no-commit", "--no-ff", c436)
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.37.0-rc1\n")
        self.commit("merge 4.36 into rc1")
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.37.0\n")
        tsv = self.run_drift(
            "list", "v4.36.0", "v4.37.0", "--tsv",
            "--src-a", str(self.toolchains / "leanprover--lean4---v4.36.0/src/lean"),
            "--src-b", str(self.toolchains / "leanprover--lean4---v4.37.0/src/lean"),
        ).stdout
        self.write("bench/gate/lean-drift.tsv", tsv.replace("\tTODO", "\tported-4.37"))
        final_437 = self.commit("bump rc1 to 4.37.0 with review")

        # Check c436 -> final_437 must only inspect (v4.36.0 -> v4.37.0), NOT intermediate v4.37.0-rc1.
        r = self.run_drift("check", c436, final_437, "--src-root", str(self.toolchains), "--no-install")
        self.assertEqual(r.returncode, 0, r.stderr)

        # Changing views.rs or reader.rs without updating lean-drift.tsv must mark Lean.ModuleData stale.
        self.write("leap/src/elab/lean_meta/reader.rs", "fn r(_: views::ModuleData) { /* 7 fields */ }\n")
        stale_view = self.commit("edit ModuleData reader")
        r = self.run_drift("check", c436, stale_view, "--src-root", str(self.toolchains), "--no-install")
        self.assertEqual(r.returncode, 1)
        self.assertIn("STALE", r.stderr)
        self.assertIn("Lean.ModuleData", r.stderr)


if __name__ == "__main__":
    unittest.main()
