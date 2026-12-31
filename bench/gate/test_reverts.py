#!/usr/bin/env python3
"""Unit tests for bench/gate/reverts.py."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent / "reverts.py"


class RevertsTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.com")
        self.write("base.txt", "base\n")
        self.commit("initial")

    def tearDown(self):
        self.tmp.cleanup()

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True).strip()

    def write(self, rel, text):
        p = self.repo / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)

    def commit(self, msg):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", msg)
        return self.git("rev-parse", "HEAD")

    def run_guard(self, main_rev, cand):
        return subprocess.run(
            [sys.executable, str(SCRIPT), main_rev, cand],
            cwd=self.repo,
            capture_output=True,
            text=True,
        )

    def test_pure_rename_of_recent_file_passes(self):
        self.write("ideas/doc.md", "line 1\nline 2\nline 3\nline 4\n")
        main_rev = self.commit("add doc")
        self.git("checkout", "-q", "-b", "cand")
        (self.repo / "lab/ideas").mkdir(parents=True, exist_ok=True)
        self.git("mv", "ideas/doc.md", "lab/ideas/doc.md")
        cand = self.commit("move doc to lab")
        res = self.run_guard(main_rev, cand)
        self.assertEqual(res.returncode, 0, res.stderr)

    def test_edited_rename_with_forward_change_passes(self):
        body = "line 1\nline 2\nline 3\nline 4\nline 5\nline 6\nline 7\n"
        self.write("ideas/doc.md", body + "[link](../bench/x.md)\n")
        self.commit("add doc")
        self.write("ideas/doc.md", body + "[link](../bench/x.md)\nmore\n")
        main_rev = self.commit("update doc")
        self.git("checkout", "-q", "-b", "cand")
        (self.repo / "lab/ideas").mkdir(parents=True, exist_ok=True)
        self.git("mv", "ideas/doc.md", "lab/ideas/doc.md")
        self.write("lab/ideas/doc.md", body + "[link](../../bench/x.md)\nmore\n")
        cand = self.commit("move doc and update link")
        res = self.run_guard(main_rev, cand)
        self.assertEqual(res.returncode, 0, res.stderr)

    def test_rename_that_reverts_content_is_caught(self):
        v1 = "line 1\nline 2\nline 3\nline 4\nline 5\nversion 1\n"
        v2 = "line 1\nline 2\nline 3\nline 4\nline 5\nversion 2\n"
        self.write("ideas/doc.md", v1)
        self.commit("add doc v1")
        self.write("ideas/doc.md", v2)
        c2 = self.commit("update doc v2")
        self.git("checkout", "-q", "-b", "cand")
        (self.repo / "lab/ideas").mkdir(parents=True, exist_ok=True)
        self.git("mv", "ideas/doc.md", "lab/ideas/doc.md")
        self.write("lab/ideas/doc.md", v1)
        cand = self.commit("move doc but stale content")
        res = self.run_guard(c2, cand)
        self.assertEqual(res.returncode, 1)
        self.assertIn("ideas/doc.md -> lab/ideas/doc.md", res.stderr)
        self.assertIn(c2[:12], res.stderr)

    def test_real_deletion_of_recent_file_still_caught(self):
        self.write("ideas/doc.md", "new file\n")
        c1 = self.commit("add doc")
        self.git("checkout", "-q", "-b", "cand")
        self.git("rm", "-q", "ideas/doc.md")
        cand = self.commit("delete doc")
        res = self.run_guard(c1, cand)
        self.assertEqual(res.returncode, 1)
        self.assertIn("ideas/doc.md", res.stderr)
        self.assertIn(c1[:12], res.stderr)

    def test_change_notes_that_a_release_moved_to_the_changelog_are_no_revert(self):
        self.write("CHANGELOG.md", "## Unreleased\n\n## 0.1\n\n- Old.\n")
        self.commit("changelog")
        self.write("changelog.d/a.md", "\n- **Faster.**\n  Much.\n- Second.\n")
        self.write("changelog.d/b.md", "- Lost.\n")
        self.write("changelog.d/c.md", "- Third.\n  - Except here.\n")
        main_rev = self.commit("notes")
        self.git("checkout", "-q", "-b", "cand")
        self.git("rm", "-q", "changelog.d/a.md", "changelog.d/b.md", "changelog.d/c.md")
        self.write("CHANGELOG.md", "## Unreleased\n\n## 0.2\n\n- **Faster.**\n  Much.\n- **4.37 only**: Second.\n- Third.\n- Fourth.\n  - Except here.\n\n## 0.1\n\n- Old.\n")
        ended = self.run_guard(main_rev, self.commit("0.2: the changelog"))
        self.assertEqual(ended.returncode, 1)
        self.assertNotIn("changelog.d/a.md", ended.stderr)
        self.assertIn("changelog.d/b.md", ended.stderr)
        self.assertIn("changelog.d/c.md", ended.stderr)  # what it said of one entry is another's there

    def test_revert_excused_by_trailer_passes(self):
        self.write("f.txt", "v1\n")
        self.commit("add f")
        self.write("f.txt", "v2\n")
        c2 = self.commit("update f")
        self.git("checkout", "-q", "-b", "cand")
        self.write("f.txt", "v1\n")
        cand = self.commit(f"revert f\n\nReverts: {c2[:12]}")
        res = self.run_guard(c2, cand)
        self.assertEqual(res.returncode, 0, res.stderr)

    def test_a_landing_named_on_main_is_named_on_the_branch_that_main_was_merged_into(self):
        """main lands a file and another, and takes the first back, naming its landing; both reach next by merges of main."""
        for name in ("feat", "other"):
            self.git("checkout", "-q", "-b", name, "main")
            self.write(f"{name}.txt", "new\n")
            self.commit(name)
            self.git("checkout", "-q", "main")
            self.git("merge", "-q", "--no-ff", name, "-m", f"land {name}")
        landings = {"feat": self.git("rev-parse", "HEAD^1"), "other": self.git("rev-parse", "HEAD")}
        self.git("checkout", "-q", "-b", "next", "HEAD~2")
        self.write("next.txt", "next's\n")
        self.commit("next's own")
        self.git("merge", "-q", "--no-ff", "main", "-m", "merge main into next")
        next_rev = self.git("rev-parse", "HEAD")
        for named, code in (("feat", 0), ("other", 1)):
            with self.subTest(named=named):
                self.git("checkout", "-q", "-B", "back", "main")
                self.git("rm", "-q", "feat.txt")
                self.commit(f"take feat back\n\nReverts: {landings[named][:10]}")
                self.git("checkout", "-q", "-B", "cand", "next")
                self.git("merge", "-q", "--no-ff", "back", "-m", "merge main into next again")
                res = self.run_guard(next_rev, "cand")
                self.assertEqual(res.returncode, code, res.stderr)

    def test_a_landing_whose_change_the_merge_discarded_names_nothing(self):
        """The branch has its own version of a file that main's landing changed, and changes it once more in the pull request
        that merges main and keeps it: going back loses the branch's edit, not main's."""
        self.git("checkout", "-q", "-b", "next")
        self.write("base.txt", "next\n")
        self.commit("next's own")
        self.git("checkout", "-q", "-b", "feat", "main")
        self.write("base.txt", "feature\n")
        self.commit("feat")
        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--no-ff", "feat", "-m", "land feat")
        landing = self.git("rev-parse", "HEAD")
        self.git("checkout", "-q", "-b", "sync", "next")
        self.write("base.txt", "next only\n")
        self.commit("next's edit")
        self.git("merge", "-q", "--no-ff", "-Xours", "main", "-m", "merge main into sync")
        self.git("checkout", "-q", "next")
        self.git("merge", "-q", "--no-ff", "sync", "-m", "land sync")
        next_rev = self.git("rev-parse", "HEAD")
        self.git("checkout", "-q", "-b", "cand")
        self.write("base.txt", "next\n")
        cand = self.commit(f"go back\n\nReverts: {landing[:12]}")
        res = self.run_guard(next_rev, cand)
        self.assertEqual(res.returncode, 1, res.stderr)

    def test_merge_commit_rename_passes_and_deletion_caught(self):
        self.git("checkout", "-q", "-b", "feat")
        self.write("ideas/merged.md", "merged content\n")
        self.commit("add merged on branch")
        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--no-ff", "feat", "-m", "merge feat")
        main_rev = self.git("rev-parse", "HEAD")

        self.git("checkout", "-q", "-b", "cand-rename")
        (self.repo / "lab/ideas").mkdir(parents=True, exist_ok=True)
        self.git("mv", "ideas/merged.md", "lab/ideas/merged.md")
        cand_rename = self.commit("rename merged")
        res = self.run_guard(main_rev, cand_rename)
        self.assertEqual(res.returncode, 0, res.stderr)

        self.git("checkout", "-q", main_rev)
        self.git("checkout", "-q", "-b", "cand-delete")
        self.git("rm", "-q", "ideas/merged.md")
        cand_delete = self.commit("delete merged")
        res = self.run_guard(main_rev, cand_delete)
        self.assertEqual(res.returncode, 1)
        self.assertIn("ideas/merged.md", res.stderr)
        self.assertIn(main_rev[:12], res.stderr)


if __name__ == "__main__":
    unittest.main()
