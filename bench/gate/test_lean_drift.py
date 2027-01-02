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

    def _setup_reviewed_436_and_437_branches(self):
        """Create a reviewed v4.36.0 `main` and a diverged v4.37.0 branch `v437`."""
        self.write("leap/src/meta/msg_data.rs", "pub fn tactic_ex(msg: &str) -> String {\n    format!(\"tactic: {msg}\")\n}\n")
        self.write("leap/src/elab/match_rewrite.rs", "pub fn rw_matcher() -> bool {\n    let skip_impl = false;\n    skip_impl\n}\n")
        base = self.commit("add untracked rust files")

        self.git("checkout", "-q", "-b", "v437")
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.37.0\n")
        self.commit("branch 4.37")

        self.git("checkout", "-q", "main")
        tsv = self.run_drift(
            "list", "v4.37.0", "v4.36.0", "--tsv",
            "--src-a", str(self.toolchains / "leanprover--lean4---v4.37.0/src/lean"),
            "--src-b", str(self.toolchains / "leanprover--lean4---v4.37.0/src/lean").replace("v4.37.0", "v4.36.0"),
        ).stdout
        self.write("bench/gate/lean-drift.tsv", tsv.replace("\tTODO", "\tkept-4.36"))
        base_reviewed = self.commit("record 4.36 drift table")
        return base, base_reviewed

    def test_dropped_foreign_change_in_conflict_requires_review_and_clears_on_backport(self):
        _, base_reviewed = self._setup_reviewed_436_and_437_branches()

        # Both branches edit leap/src/meta/msg_data.rs differently, causing a conflict on merge.
        self.write("leap/src/meta/msg_data.rs", "pub fn tactic_ex(msg: &str) -> String {\n    format!(\"tactic failed: {msg}\")\n}\n")
        base_436 = self.commit("4.36 edit msg_data")

        self.git("checkout", "-q", "v437")
        self.write(
            "leap/src/meta/msg_data.rs",
            "pub fn tactic_ex(msg: &str) -> String {\n"
            "    if msg.is_empty() { return \"tactic failed\".to_string(); }\n"
            "    format!(\"tactic failed: {msg}\")\n"
            "}\n",
        )
        c437 = self.commit("4.37 fix empty tactic_ex message")

        # Merge v437 into main (4.36), resolving conflict by dropping 4.37's fix (--ours).
        self.git("checkout", "-q", "main")
        subprocess.run(["git", "merge", "-q", "--no-commit", "--no-ff", c437], cwd=self.repo, capture_output=True)
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        self.write("leap/src/meta/msg_data.rs", "pub fn tactic_ex(msg: &str) -> String {\n    format!(\"tactic failed: {msg}\")\n}\n")
        merged_dropped = self.commit("merge 4.37 dropping msg_data fix")

        r = self.run_drift("check", base_436, merged_dropped, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 1)
        self.assertIn("UNREVIEWED dropped    leap/src/meta/msg_data.rs", r.stderr)
        self.assertIn("if msg.is_empty()", r.stderr)

        # Backporting the dropped line in a follow-up commit clears the check without needing a TSV row.
        self.write(
            "leap/src/meta/msg_data.rs",
            "pub fn tactic_ex(msg: &str) -> String {\n"
            "    if msg.is_empty() { return \"tactic failed\".to_string(); }\n"
            "    format!(\"tactic failed: {msg}\")\n"
            "}\n",
        )
        fixed = self.commit("backport empty tactic_ex fix")
        r = self.run_drift("check", base_436, fixed, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 0, r.stderr)

        # Recording a reviewed `dropped` row on the dropped state also passes, and a new drop later flags STALE.
        self.git("checkout", "-q", "-b", "reviewed-drop", merged_dropped)
        r_unrev = self.run_drift("check", base_436, merged_dropped, "--src-root", str(self.toolchains))
        row_line = next(l.strip() for l in r_unrev.stderr.splitlines() if "\tdropped\tleap/src/meta/msg_data.rs\t" in l)
        cur_tsv = (self.repo / "bench/gate/lean-drift.tsv").read_text()
        self.write("bench/gate/lean-drift.tsv", cur_tsv + row_line.replace("<resolution>", "4.37-only-checked") + "\n")
        reviewed_head = self.commit("record dropped msg_data review")
        r = self.run_drift("check", base_436, reviewed_head, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 0, r.stderr)

        # Second merge dropping a new line in msg_data.rs must flag STALE.
        self.git("checkout", "-q", "v437")
        self.write(
            "leap/src/meta/msg_data.rs",
            "pub fn tactic_ex(msg: &str) -> String {\n"
            "    let trimmed = msg.trim();\n"
            "    if trimmed.is_empty() { return \"tactic failed\".to_string(); }\n"
            "    format!(\"tactic failed: {trimmed}\")\n"
            "}\n",
        )
        c437_2 = self.commit("4.37 trim msg_data")
        self.git("checkout", "-q", "reviewed-drop")
        subprocess.run(["git", "merge", "-q", "--no-commit", "--no-ff", c437_2], cwd=self.repo, capture_output=True)
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        self.write("leap/src/meta/msg_data.rs", "pub fn tactic_ex(msg: &str) -> String {\n    format!(\"tactic failed: {msg}\")\n}\n")
        merged_2 = self.commit("second merge dropping new msg_data change")
        r = self.run_drift("check", reviewed_head, merged_2, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 1)
        self.assertIn("STALE      dropped    leap/src/meta/msg_data.rs", r.stderr)
        self.assertIn("let trimmed = msg.trim();", r.stderr)

    def test_dropped_pure_deletion_and_post_merge_revert_are_caught(self):
        self._setup_reviewed_436_and_437_branches()

        # Pure deletion on v437 (removing a buggy line) kept on 4.36, plus a clean merge reverted post-merge.
        self.write(
            "leap/src/elab/match_rewrite.rs",
            "pub fn rw_matcher() -> bool {\n"
            "    let bad_guard = true;\n"
            "    bad_guard\n"
            "}\n",
        )
        base_436 = self.commit("4.36 match_rewrite")

        self.git("checkout", "-q", "v437")
        self.write(
            "leap/src/elab/match_rewrite.rs",
            "pub fn rw_matcher() -> bool {\n"
            "    true\n"
            "}\n",
        )
        self.write(
            "leap/src/meta/msg_data.rs",
            "pub fn tactic_ex(msg: &str) -> String {\n"
            "    let clean_fix = msg.len();\n"
            "    format!(\"tactic({clean_fix}): {msg}\")\n"
            "}\n",
        )
        c437 = self.commit("4.37 delete bad_guard and fix msg_data")

        self.git("checkout", "-q", "main")
        subprocess.run(["git", "merge", "-q", "--no-commit", "--no-ff", c437], cwd=self.repo, capture_output=True)
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        # Keep bad_guard (dropping v437's deletion), take msg_data cleanly in the merge commit.
        self.write(
            "leap/src/elab/match_rewrite.rs",
            "pub fn rw_matcher() -> bool {\n"
            "    let bad_guard = true;\n"
            "    let skip_impl = false;\n"
            "    bad_guard && skip_impl\n"
            "}\n",
        )
        self.commit("merge keeping bad_guard")
        # Revert msg_data fix in a follow-up commit before HEAD.
        self.write("leap/src/meta/msg_data.rs", "pub fn tactic_ex(msg: &str) -> String {\n    format!(\"tactic: {msg}\")\n}\n")
        reverted = self.commit("post-merge revert of msg_data fix")

        r = self.run_drift("check", base_436, reverted, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 1)
        self.assertIn("UNREVIEWED dropped    leap/src/elab/match_rewrite.rs", r.stderr)
        self.assertIn("UNREVIEWED dropped    leap/src/meta/msg_data.rs", r.stderr)
        self.assertIn("let clean_fix = msg.len();", r.stderr)

    def test_dropped_ignores_clean_merges_cherry_picks_comments_and_tests(self):
        self._setup_reviewed_436_and_437_branches()

        # Cherry-pick fix onto 4.36 before merge; add a test file.
        self.write(
            "leap/src/meta/msg_data.rs",
            "pub fn tactic_ex(msg: &str) -> String {\n"
            "    let shared_fix = true;\n"
            "    format!(\"tactic({shared_fix}): {msg}\")\n"
            "}\n"
            "#[cfg(test)]\n"
            "mod tests {\n"
            "    #[test] fn t() { let _ = 1; }\n"
            "}\n",
        )
        self.write("leap/src/meta/msg_tests.rs", "fn t() { let _ = 36; }\n")
        base_436 = self.commit("4.36 cherry-pick + tests")

        self.git("checkout", "-q", "v437")
        self.write(
            "leap/src/meta/msg_data.rs",
            "// 4.37-only comment\n"
            "pub fn tactic_ex(msg: &str) -> String {\n"
            "    let shared_fix = true;\n"
            "    format!(\"tactic({shared_fix}): {msg}\")\n"
            "}\n"
            "#[cfg(test)]\n"
            "mod tests {\n"
            "    #[test] fn t() { let _ = 437; }\n"
            "}\n",
        )
        self.write("leap/src/meta/msg_tests.rs", "fn t() { let _ = 37; }\n")
        c437 = self.commit("4.37 same fix + comment + cfg(test) + _tests.rs")

        self.git("checkout", "-q", "main")
        subprocess.run(["git", "merge", "-q", "--no-commit", "--no-ff", c437], cwd=self.repo, capture_output=True)
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        # Keep 4.36's comment-free msg_data, 4.36's cfg(test), and 4.36's _tests.rs.
        self.write(
            "leap/src/meta/msg_data.rs",
            "pub fn tactic_ex(msg: &str) -> String {\n"
            "    let shared_fix = true;\n"
            "    format!(\"tactic({shared_fix}): {msg}\")\n"
            "}\n"
            "#[cfg(test)]\n"
            "mod tests {\n"
            "    #[test] fn t() { let _ = 1; }\n"
            "}\n",
        )
        self.write("leap/src/meta/msg_tests.rs", "fn t() { let _ = 36; }\n")
        merged = self.commit("merge keeping 4.36 tests/comments")

        r = self.run_drift("check", base_436, merged, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_dropped_kernel_file_accepts_pending_and_only_reflags_on_foreign_change(self):
        self._setup_reviewed_436_and_437_branches()

        self.write("kernel/src/check.rs", "pub fn k() -> u32 { 36 }\n")
        base_436 = self.commit("4.36 kernel")

        self.git("checkout", "-q", "v437")
        self.write("kernel/src/check.rs", "pub fn k() -> u32 { 37 }\n")
        c437_1 = self.commit("4.37 kernel change 1")

        self.git("checkout", "-q", "main")
        subprocess.run(["git", "merge", "-q", "--no-commit", "--no-ff", c437_1], cwd=self.repo, capture_output=True)
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        self.write("kernel/src/check.rs", "pub fn k() -> u32 { 36 }\n")
        m1 = self.commit("merge 1 keeping 4.36 kernel")

        r = self.run_drift("check", base_436, m1, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 1)
        self.assertIn("UNREVIEWED dropped    kernel/src/check.rs", r.stderr)

        # Kernel team records `pending #1770`.
        row = next(l.strip() for l in r.stderr.splitlines() if "\tdropped\tkernel/src/check.rs\t" in l)
        cur_tsv = (self.repo / "bench/gate/lean-drift.tsv").read_text()
        self.write("bench/gate/lean-drift.tsv", cur_tsv + row.replace("<resolution>", "pending #1770") + "\n")
        m1_reviewed = self.commit("record pending kernel row")
        r = self.run_drift("check", base_436, m1_reviewed, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 0, r.stderr)

        # Next merge without touching kernel/src/check.rs on v437 must NOT ask about it again.
        self.git("checkout", "-q", "v437")
        self.write("leap/src/meta/unrelated.rs", "pub fn u() -> u32 { 1 }\n")
        c437_2 = self.commit("4.37 non-kernel change")
        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--no-commit", "--no-ff", c437_2)
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        m2 = self.commit("merge 2 without kernel change")
        r = self.run_drift("check", m1_reviewed, m2, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 0, r.stderr)

        # Third merge where v437 changes kernel/src/check.rs again must flag STALE.
        self.git("checkout", "-q", "v437")
        self.write("kernel/src/check.rs", "pub fn k() -> u32 { 370 }\n")
        c437_3 = self.commit("4.37 kernel change 2")
        self.git("checkout", "-q", "main")
        subprocess.run(["git", "merge", "-q", "--no-commit", "--no-ff", c437_3], cwd=self.repo, capture_output=True)
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        self.write("kernel/src/check.rs", "pub fn k() -> u32 { 36 }\n")
        m3 = self.commit("merge 3 keeping 4.36 kernel")
        r = self.run_drift("check", m2, m3, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 1)
        self.assertIn("STALE      dropped    kernel/src/check.rs", r.stderr)

    def test_dropped_two_merges_when_later_foreign_parent_removes_line(self):
        _, base_436 = self._setup_reviewed_436_and_437_branches()

        # Merge 1 brings in a temporary helper line cleanly; Merge 2 removes it cleanly on v437.
        self.git("checkout", "-q", "v437")
        self.write(
            "leap/src/meta/msg_data.rs",
            "pub fn tactic_ex(msg: &str) -> String {\n"
            "    let temp_var = 1;\n"
            "    format!(\"tactic({temp_var}): {msg}\")\n"
            "}\n",
        )
        c1 = self.commit("4.37 add temp_var")

        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--no-commit", "--no-ff", c1)
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        self.commit("merge 1 taking temp_var")

        self.git("checkout", "-q", "v437")
        self.write(
            "leap/src/meta/msg_data.rs",
            "pub fn tactic_ex(msg: &str) -> String {\n"
            "    format!(\"tactic: {msg}\")\n"
            "}\n",
        )
        c2 = self.commit("4.37 remove temp_var")

        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--no-commit", "--no-ff", c2)
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        merged2 = self.commit("merge 2 removing temp_var")

        r = self.run_drift("check", base_436, merged2, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_dropped_absent_file_and_ours_merge_are_caught(self):
        _, base_436 = self._setup_reviewed_436_and_437_branches()

        self.git("checkout", "-q", "v437")
        self.write("leap/src/elab/new_fix.rs", "pub fn fix_check() -> bool {\n    true\n}\n")
        c437 = self.commit("4.37 add new_fix.rs")

        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "-s", "ours", "-m", "ours merge dropping new_fix.rs", c437)
        merged = self.git("rev-parse", "HEAD")

        r = self.run_drift("check", base_436, merged, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 1)
        self.assertIn("UNREVIEWED dropped    leap/src/elab/new_fix.rs", r.stderr)
        self.assertIn("file absent in target", r.stderr)
        self.assertIn("pub fn fix_check() -> bool {", r.stderr)

    def test_octopus_cross_version_merge_fails_cleanly(self):
        _, base_436 = self._setup_reviewed_436_and_437_branches()

        self.git("checkout", "-q", "-b", "side436", base_436)
        self.write("leap/src/side.rs", "pub fn side() {}\n")
        c_side = self.commit("4.36 side branch")

        self.git("checkout", "-q", "v437")
        self.write("leap/src/other.rs", "pub fn other() {}\n")
        c437 = self.commit("4.37 change")

        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--no-commit", "--no-ff", c_side, c437)
        self.write("leap/lean-meta/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        octopus = self.commit("octopus merge")

        r = self.run_drift("check", base_436, octopus, "--src-root", str(self.toolchains))
        self.assertEqual(r.returncode, 1)
        self.assertIn("unsupported octopus cross-version merge", r.stderr)
        self.assertNotIn("Traceback", r.stderr)


if __name__ == "__main__":
    unittest.main()
