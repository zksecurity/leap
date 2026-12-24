#!/usr/bin/env python3
"""Unit tests for bench/gate/lean-drift.py."""
from pathlib import Path
import os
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

        # Synthetic Lean 4.36 and 4.37 source trees, exercising `mutual ... end`,
        # `@[expose] public section ... end`, `class inductive`, `builtin_simproc`,
        # char literal `'"'`, and `register_builtin_option`.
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
@[expose] public section
def afterMutual (n : Nat) : Nat := n + 1
end
def afterPublicSection (c : Char) : Bool := c == '"' -- trailing comment
class inductive MyClass : Type where
  | mk : MyClass
builtin_simproc [simp] reduceFoo (Nat.succ _) := fun _ => pure .continue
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
@[expose] public section
def afterMutual (n : Nat) : Nat := n + 2
end
def afterPublicSection (c : Char) : Bool := c == '"' && true -- trailing comment
class inductive MyClass : Type where
  | mk (x : Nat) : MyClass
builtin_simproc [simp] reduceFoo (Nat.succ _) := fun _ => pure .done
end Lean
""")
        self.write_lean("v4.36.0", "Lean/Meta/SynthInstance.lean", """
namespace Lean.Meta
def synthInstanceCore? (x : Nat) : Nat := x
def citedOnlyFn (x : Nat) : Nat := x
end Lean.Meta
""")
        self.write_lean("v4.37.0", "Lean/Meta/SynthInstance.lean", """
namespace Lean.Meta
def synthInstanceCore? (x : Nat) : Nat := x + 10
def citedOnlyFn (x : Nat) : Nat := x + 99
end Lean.Meta
""")
        self.write_lean("v4.36.0", "Lean/Elab/App.lean", """
namespace Lean.Elab.Term
def elabAppArgs (x : Nat) : Nat := x
end Lean.Elab.Term
""")
        self.write_lean("v4.37.0", "Lean/Elab/App.lean", """
namespace Lean.Elab.Term
def elabAppArgs (x : Nat) : Nat := x + 5
end Lean.Elab.Term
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
        self.write(
            "leap/lean-rt/src/overrides.list",
            "Lean.Meta.synthInstanceCore? as SynthInstanceCore\n"
            "Lean.afterMutual as AfterMutual\n"
            "Lean.afterPublicSection as AfterPublicSection\n"
            "Lean.reduceFoo as ReduceFoo\n",
        )
        self.write(
            "leap/lean-rt/src/views.list",
            "Lean.ModuleData\n"
            "Lean.MyClass\n",
        )
        self.write(
            "leap/lean-rt/src/views.rs",
            "/// `Lean.ModuleData`\n"
            "pub enum ModuleData {}\n"
            "impl Shape for ModuleData { fn shape() { /* 5 fields */ } }\n"
            "impl Obj<ModuleData> { pub fn helper() {} }\n"
            "/// `Lean.MyClass`\n"
            "pub enum MyClass {}\n"
            "impl Shape for MyClass { fn shape() { /* 0 fields */ } }\n",
        )
        self.write("bench/gate/lean-ports.tsv", "# manual additions only\n")
        self.write(
            "leap/src/elab/lean_meta/boundary.rs",
            'prim! {\n'
            '    fn synth_core() for lean_rt::overrides::SynthInstanceCore => () { 1 }\n'
            '}\n'
            'fn unrelated_fn() { let _ = 1; }\n'
            'pub fn register() {\n'
            '    rt.over("Lean.Environment.find?", x, Own::Borrow);\n'
            '}\n',
        )
        self.write(
            "leap/src/elab/app.rs",
            "// Port of Elab/App.lean\n"
            "/// Lean's `citedOnlyFn`: test doc-comment citation.\n"
            "pub fn cited_port() {}\n",
        )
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
        self.write("leap/src/meta/mod.rs", 'pub fn opt() { let _ = "shiftLeft.threshold"; let _ = 2; }\n')
        head = self.commit("ordinary 4.36 change")
        empty = self.root / "empty-toolchains"
        empty.mkdir()
        r = self.run_drift("check", self.base436, head, "--src-root", str(empty))
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(r.stderr, "")

    def test_missing_toolchain_fails_cleanly_without_install(self):
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.37.0\n")
        bump = self.commit("bump to 4.37")
        empty = self.root / "empty-toolchains"
        empty.mkdir()
        env = dict(os.environ, ELAN_HOME=str(empty))
        r = subprocess.run(
            [sys.executable, str(SCRIPT), "check", self.base436, bump, "--src-root", str(empty)],
            cwd=self.repo, capture_output=True, text=True, env=env,
        )
        self.assertEqual(r.returncode, 1)
        self.assertIn("missing Lean source", r.stderr)
        self.assertNotIn("Traceback", r.stderr)

    def test_list_handles_mutual_public_section_class_inductive_simproc_and_auto_ports(self):
        r = self.run_drift(
            "list", "v4.36.0", "v4.37.0",
            "--src-a", str(self.toolchains / "leanprover--lean4---v4.36.0/src/lean"),
            "--src-b", str(self.toolchains / "leanprover--lean4---v4.37.0/src/lean"),
        )
        self.assertEqual(r.returncode, 0, r.stderr)
        # Declarations after `mutual ... end` and inside/after `@[expose] public section` keep `Lean.` namespace.
        self.assertIn("override   changed    Lean.afterMutual", r.stdout)
        self.assertIn("override   changed    Lean.afterPublicSection", r.stdout)
        self.assertIn("override   changed    Lean.reduceFoo", r.stdout)
        self.assertIn("override   changed    Lean.Environment.find?", r.stdout)
        self.assertIn("override   changed    Lean.Meta.synthInstanceCore?", r.stdout)
        self.assertIn("view       changed    Lean.ModuleData", r.stdout)
        self.assertIn("view       changed    Lean.MyClass", r.stdout)
        # Auto-discovered `.lean` citation and doc-comment declaration citation.
        self.assertIn("port       changed    Lean/Elab/App.lean", r.stdout)
        self.assertIn("cited      changed    Lean.Meta.citedOnlyFn", r.stdout)
        self.assertIn("option     new        shiftLeft.threshold", r.stdout)
        self.assertNotIn("unresolved", r.stdout)

    def test_manual_runtime_port_tracks_its_implementation(self):
        path = "leap/leap-sys/src/process.rs"
        self.write("bench/gate/lean-ports.tsv", f"Lean/Environment.lean\t{path}\n")

        def port_row(n):
            self.write(path, f"pub fn spawn() -> u32 {{ {n} }}\n")
            self.commit(f"runtime edit {n}")
            r = self.run_drift(
                "list", "v4.36.0", "v4.37.0", "--tsv",
                "--src-a", str(self.toolchains / "leanprover--lean4---v4.36.0/src/lean"),
                "--src-b", str(self.toolchains / "leanprover--lean4---v4.37.0/src/lean"),
            )
            self.assertEqual(r.returncode, 0, r.stderr)
            return next(row for row in r.stdout.splitlines() if "\tport\tLean/Environment.lean\t" in row)

        self.assertNotEqual(port_row(1), port_row(2))
        self.write("leap/src/environment.rs", "// Port of Lean/Environment.lean\npub fn lookup() {}\n")
        self.assertNotEqual(port_row(3), port_row(4))

    def test_unresolved_items_are_reported_and_require_review(self):
        self.write(
            "leap/lean-rt/src/overrides.list",
            "Lean.Meta.synthInstanceCore? as SynthInstanceCore\n"
            "Lean.Expr.data as ExprData\n",
        )
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.37.0\n")
        bump = self.commit("add unresolved override and bump")
        r = self.run_drift("check", self.base436, bump, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 1)
        self.assertIn("UNREVIEWED unresolved override:Lean.Expr.data", r.stderr)

        tsv = self.run_drift(
            "list", "v4.36.0", "v4.37.0", "--tsv",
            "--src-a", str(self.toolchains / "leanprover--lean4---v4.36.0/src/lean"),
            "--src-b", str(self.toolchains / "leanprover--lean4---v4.37.0/src/lean"),
        ).stdout
        self.assertIn("\tunresolved\toverride:Lean.Expr.data\t-\t-\t", tsv)
        self.write("bench/gate/lean-drift.tsv", tsv.replace("\tTODO", "\tc-extern-checked"))
        done = self.commit("review all including unresolved")
        r = self.run_drift("check", self.base436, done, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_item_scoped_code_hash_ignores_unrelated_edits_and_flags_item_edits(self):
        self.write("leap/src/elab/lean_meta/reader.rs", "fn r(_: views::ModuleData) {}\nfn other() {}\n")
        base = self.commit("add reader")

        self.git("checkout", "-q", "-b", "v437")
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.37.0\n")
        # Edit an unrelated function in boundary.rs, an unrelated function in reader.rs,
        # and a helper method outside `impl Shape` in views.rs: none should invalidate code hashes.
        self.write(
            "leap/src/elab/lean_meta/boundary.rs",
            'prim! {\n'
            '    fn synth_core() for lean_rt::overrides::SynthInstanceCore => () { 1 }\n'
            '}\n'
            'fn unrelated_fn() { let _ = 999; }\n'
            'pub fn register() {\n'
            '    rt.over("Lean.Environment.find?", x, Own::Borrow);\n'
            '}\n',
        )
        self.write("leap/src/elab/lean_meta/reader.rs", "fn r(_: views::ModuleData) {}\nfn other() { let _ = 2; }\n")
        self.write(
            "leap/lean-rt/src/views.rs",
            "/// `Lean.ModuleData`\n"
            "pub enum ModuleData {}\n"
            "impl Shape for ModuleData { fn shape() { /* 5 fields */ } }\n"
            "impl Obj<ModuleData> { pub fn helper() { /* refactored */ } }\n"
            "/// `Lean.MyClass`\n"
            "pub enum MyClass {}\n"
            "impl Shape for MyClass { fn shape() { /* 0 fields */ } }\n",
        )
        c437_unrelated = self.commit("4.37 unrelated edits in same files")

        self.git("checkout", "-q", "main")
        tsv = self.run_drift(
            "list", "v4.37.0", "v4.36.0", "--tsv",
            "--src-a", str(self.toolchains / "leanprover--lean4---v4.37.0/src/lean"),
            "--src-b", str(self.toolchains / "leanprover--lean4---v4.36.0/src/lean"),
        ).stdout
        self.write("bench/gate/lean-drift.tsv", tsv.replace("\tTODO", "\tkept-4.36"))
        base_reviewed = self.commit("record 4.36 review")

        self.git("merge", "-q", "--no-commit", "--no-ff", c437_unrelated)
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        merge_ok = self.commit("merge unrelated edits in same files")
        r = self.run_drift("check", base_reviewed, merge_ok, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 0, r.stderr)

        # Now edit the override's own `prim!` block, the `views::ModuleData` line, and the body
        # of the `cited` function (without touching its doc comment or signature): all must flag STALE.
        self.git("checkout", "-q", "v437")
        self.write(
            "leap/src/elab/lean_meta/boundary.rs",
            'prim! {\n'
            '    fn synth_core() for lean_rt::overrides::SynthInstanceCore => () { 42 }\n'
            '}\n'
            'fn unrelated_fn() { let _ = 999; }\n'
            'pub fn register() {\n'
            '    rt.over("Lean.Environment.find?", x, Own::Borrow);\n'
            '}\n',
        )
        self.write("leap/src/elab/lean_meta/reader.rs", "fn r(_: views::ModuleData) { /* 7 fields */ }\nfn other() { let _ = 2; }\n")
        self.write(
            "leap/src/elab/app.rs",
            "// Port of Elab/App.lean\n"
            "/// Lean's `citedOnlyFn`: test doc-comment citation.\n"
            "pub fn cited_port() { let _ = 7; }\n",
        )
        c437_real = self.commit("4.37 edit prim, view user, and cited body")

        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--no-commit", "--no-ff", c437_real)
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        merge_stale = self.commit("merge real changes without review")
        r = self.run_drift("check", merge_ok, merge_stale, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 1)
        self.assertIn("STALE      override   Lean.Meta.synthInstanceCore?", r.stderr)
        self.assertIn("STALE      view       Lean.ModuleData", r.stderr)
        self.assertIn("STALE      cited      Lean.Meta.citedOnlyFn", r.stderr)

    def test_new_override_does_not_fall_back_to_parent_structure_and_intermediate_rc_ignored(self):
        self.write(
            "leap/lean-rt/src/overrides.list",
            "Lean.Meta.synthInstanceCore? as SynthInstanceCore\n"
            "Lean.Environment.equalBudgeted as EnvEqBudget\n"
            "_private.Lean.Environment.0.Lean.Environment.helper._redArg as EnvHelper\n"
            "Lean.mutualA._at_.Foo.spec_0 as MutualASpec\n",
        )
        self.commit("add new and specialized overrides")
        r = self.run_drift(
            "list", "v4.36.0", "v4.37.0",
            "--src-a", str(self.toolchains / "leanprover--lean4---v4.36.0/src/lean"),
            "--src-b", str(self.toolchains / "leanprover--lean4---v4.37.0/src/lean"),
        )
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("override   new        Lean.Environment.equalBudgeted", r.stdout)
        self.assertIn("override   changed    _private.Lean.Environment.0.Lean.Environment.helper._redArg", r.stdout)
        self.assertIn("override   changed    Lean.mutualA._at_.Foo.spec_0", r.stdout)

        # Intermediate RC toolchain in branch history must not inject spurious pairs.
        self.git("checkout", "-q", "-b", "bump-via-rc")
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.37.0-rc1\n")
        self.commit("bump to rc1")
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
        r = self.run_drift("check", c436, final_437, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 0, r.stderr)


if __name__ == "__main__":
    unittest.main()
