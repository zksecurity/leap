"""changelog.py: the section of a release, from the files of its changes, and that branches with these files merge."""
from __future__ import annotations

import importlib.util
from pathlib import Path
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("changelog", HERE / "changelog.py")
assert SPEC and SPEC.loader
changelog = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(changelog)
START = "# Changelog\n\n## Unreleased\n\n## 4.37-0.18, 4.36-0.18\n\n- Old.\n"


class Changelog(unittest.TestCase):
    def setUp(self) -> None:
        where = tempfile.TemporaryDirectory()
        self.addCleanup(where.cleanup)
        self.root = Path(where.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "t")
        self.git("config", "user.email", "t@t")
        self.commit({"CHANGELOG.md": START})

    def git(self, *args: str) -> str:
        return subprocess.run(["git", "-C", str(self.root), *args], check=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True).stdout.strip()

    def commit(self, files: dict[str, str]) -> str:
        for name, text in files.items():
            (self.root / name).parent.mkdir(exist_ok=True)
            (self.root / name).write_text(text)
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", "x")
        return self.git("rev-parse", "HEAD")

    def branch(self, name: str, start: str, files: dict[str, str]) -> str:
        self.git("checkout", "-q", "-b", name, start)
        return self.commit(files)

    def release(self, **commits: str) -> str:
        """The changelog that this checkout then has, committed; `v4_37` stands for the tag 4.37-0.19."""
        changelog.section(self.root, {f"{v[1:].replace('_', '.')}-0.19": commit for v, commit in commits.items()})
        self.commit({})
        return (self.root / "CHANGELOG.md").read_text()

    def release_as(self, tag: str, commit: str) -> str:
        changelog.section(self.root, {tag: commit})
        self.commit({})
        return (self.root / "CHANGELOG.md").read_text()

    def left(self) -> list[str]:
        return sorted(p.name for p in (self.root / "changelog.d").glob("*"))

    def test_the_section_of_two_lines(self) -> None:
        self.commit({"changelog.d/fast.md": "- Faster.\n  - By half.\n- Smaller.\n", "changelog.d/both.md": "- For both.\n"})
        old = self.branch("lean-4.36", "main", {"changelog.d/a-kernel.md": "- A fix.\n", "changelog.d/said.md": "- **4.36 only**: Said.\n"})
        self.git("checkout", "-q", "main")
        cut = self.commit({"changelog.d/new.md": "- For the new one.\n"})
        self.commit({"changelog.d/later.md": "- Later.\n"})
        text = self.release(v4_37=cut, v4_36=old)
        self.assertEqual(text, "# Changelog\n\n## Unreleased\n\n## 4.37-0.19, 4.36-0.19\n\n- **4.36 only**: A fix.\n- For both.\n- Faster.\n  - By half.\n- Smaller.\n"
                         "- **4.37 only**: For the new one.\n- **4.36 only**: Said.\n\n## 4.37-0.18, 4.36-0.18\n\n- Old.\n")
        self.assertEqual(self.left(), ["later.md"])
        # The other line, with the same arguments: the same section, and no conflict as main is merged.
        self.git("checkout", "-q", "lean-4.36")
        self.assertEqual(self.release(v4_37=cut, v4_36=old), text)
        self.assertEqual(self.left(), [])
        self.git("merge", "-q", "main", "-m", "x")
        self.assertEqual((self.root / "CHANGELOG.md").read_text(), text)
        self.assertEqual(self.left(), ["later.md"])

    def test_changes_never_conflict(self) -> None:
        for name in ("one", "two", "three"):
            self.branch(name, "main", {f"changelog.d/{name}.md": f"- {name}.\n"})
        self.branch("next", "main", {"changelog.d/next.md": "- For the next.\n"})
        self.git("checkout", "-q", "main")
        for name in ("two", "one"):
            self.git("merge", "-q", "--no-ff", "-m", "x", name)
        self.git("checkout", "-q", "next")
        self.git("merge", "-q", "-m", "x", "main")
        # Released from a commit that main has left behind, on a branch of its own, which main then merges.
        cut = self.git("rev-parse", "main")
        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", "x", "three")
        self.git("checkout", "-q", "-b", "release", cut)
        text = self.release(v4_37=cut)
        self.assertIn("## 4.37-0.19\n\n- one.\n- two.\n\n## 4.37-0.18", text)
        for line, left in (("main", ["three.md"]), ("next", ["next.md", "three.md"])):
            self.git("checkout", "-q", line)
            self.git("merge", "-q", "-m", "x", "release" if line == "main" else "main")
            self.assertEqual((self.left(), (self.root / "CHANGELOG.md").read_text()), (left, text))

    def test_a_file_of_other_words_after_the_cut_stays(self) -> None:
        cut = self.commit({"changelog.d/x.md": "- Fix.\n"})
        self.commit({"changelog.d/x.md": "- Later fix.\n"})
        self.assertIn("0.19\n\n- Fix.\n\n##", self.release(v4_37=cut))
        self.assertEqual((self.root / "changelog.d/x.md").read_text(), "- Later fix.\n")

    def test_a_file_that_changes_after_the_cut_or_differs_between_the_lines(self) -> None:
        first = self.commit({"changelog.d/x.md": "- One.\n- Two.\n  - More.\n", "changelog.d/y.md": "- Y.\n"})
        old = self.branch("lean-4.36", "main", {"changelog.d/x.md": "- One.\n- Of the old line.\n"})
        self.git("checkout", "-q", "main")
        self.commit({"changelog.d/x.md": "- Before it.\n- One.\n- Two.\n  - More.\n- Added after the cut.\n  - Its detail.\n"})
        text = self.release(v4_37=first, v4_36=old)
        self.assertIn("4.36-0.19\n\n- One.\n- **4.37 only**: Two.\n  - More.\n- **4.36 only**: Of the old line.\n- Y.\n\n## 4.37-0.18", text)
        self.assertEqual((self.left(), (self.root / "changelog.d/x.md").read_text()), (["x.md"], "- Before it.\n- Added after the cut.\n  - Its detail.\n"))
        # Every entry is in the changelog or still in its file.
        self.assertIn("## 4.37-0.20\n\n- Before it.\n- Added after the cut.\n  - Its detail.\n\n## 4.37-0.19", self.release_as("4.37-0.20", self.git("rev-parse", "HEAD")))
        self.assertEqual(self.left(), [])

    def test_entries_of_the_changelog_itself(self) -> None:
        cut = self.commit({"CHANGELOG.md": START.replace("Unreleased\n", "Unreleased\n\n- First.\n- Second.\n  - More.\n"), "changelog.d/x.md": "- X.\n"})
        self.commit({"CHANGELOG.md": START.replace("Unreleased\n", "Unreleased\n\n- First.\n- After the cut.\n- Second.\n  - More.\n")})
        self.assertIn("## Unreleased\n\n## 4.37-0.19\n\n- First.\n- Second.\n  - More.\n- X.\n\n## 4.37-0.18", self.release(v4_37=cut))
        [name] = self.left()
        self.assertRegex(name, r"^after-the-cut-[0-9a-f]{8}\.md$")
        self.assertEqual((self.root / "changelog.d" / name).read_text(), "- After the cut.\n")

    def test_the_section_is_the_arguments_alone(self) -> None:
        def under(entries: str) -> str:
            return START.replace("Unreleased\n", f"Unreleased\n\n{entries}")
        cut = self.commit({"CHANGELOG.md": under("- First.\n- Second.\n"), "changelog.d/x.md": "- X.\n"})
        old = self.branch("lean-4.36", "main", {"CHANGELOG.md": under("- Second.\n- First.\n- Old.\n- Of the old line.\n  - More.\n"), "changelog.d/x.md": "- X, there.\n"})
        made = "## 4.37-0.19, 4.36-0.19\n\n- First.\n- Second.\n- **4.37 only**: X.\n- **4.36 only**: X, there.\n\n## 4.37-0.18"
        # Here too: more, in another order, and one a second time, which stays.
        self.branch("next", "main", {"CHANGELOG.md": under("- Second.\n- For the next.\n- First.\n- First.\n")})
        texts = {}
        for line, later in (("lean-4.36", ["- Of the old line.\n  - More.\n", "- Old.\n"]), ("next", ["- First.\n", "- For the next.\n"]), ("main", [])):
            self.git("checkout", "-q", line)
            notes = changelog.section(self.root, {"4.37-0.19": cut, "4.36-0.19": old})
            self.commit({})
            texts[line] = (self.root / "CHANGELOG.md").read_text()
            self.assertIn("## Unreleased\n\n" + made, texts[line], line)
            self.assertEqual(sorted(p.read_text() for p in (self.root / "changelog.d").glob("*")), later, line)
            self.assertEqual(notes, [] if line == "lean-4.36" else [f"4.36-0.19's CHANGELOG.md has this under Unreleased, and this checkout nowhere: {entry}"
                                                                    for entry in ["- Of the old line.\n  - More."]], line)
        self.assertEqual(len(set(texts.values())), 1)
        # And so the lines merge, also after main has gone on, and with the same leftover on two of them.
        self.commit({"changelog.d/main.md": "- On main.\n"})
        for line, n in (("lean-4.36", 3), ("next", 3)):
            self.git("checkout", "-q", line)
            self.git("merge", "-q", "-m", "x", "main")
            self.assertEqual(((self.root / "CHANGELOG.md").read_text(), len(self.left())), (texts["main"], n))

    def test_what_landed_on_the_changelog_after_the_cut_merges(self) -> None:
        first = START.replace("Unreleased\n", "Unreleased\n\n- One.\n- Two.\n")
        cut = self.commit({"CHANGELOG.md": first})
        main = self.commit({"CHANGELOG.md": first.replace("- One.\n", "- One.\n- Added since, on main.\n").replace("- Two.\n", "- Two.\n- And last.\n")})
        old = self.branch("lean-4.36", cut, {"changelog.d/y.md": "- Y.\n"})
        self.commit({"CHANGELOG.md": first.replace("- Two.\n", "- Added since cut.\n- Two.\n")})
        # The other line took main's in before the release, too.
        self.branch("next", main, {"changelog.d/next.md": "- For the next.\n"})
        for line in ("main", "lean-4.36", "next"):
            self.git("checkout", "-q", line)
            self.release(v4_37=cut, v4_36=old)
        for line, count in (("lean-4.36", 3), ("next", 3)):
            self.git("checkout", "-q", line)
            self.git("merge", "-q", "-m", "x", "main")
            text = (self.root / "CHANGELOG.md").read_text()
            self.assertIn("## Unreleased\n\n## 4.37-0.19, 4.36-0.19\n\n- One.\n- Two.\n- **4.36 only**: Y.\n\n## 4.37-0.18", text)
            self.assertEqual(len(self.left()), count, self.left())

    def test_an_entry_that_is_there_twice(self) -> None:
        for files in ({"changelog.d/a.md": "- Same.\n- B.\n- Same.\n"}, {"changelog.d/a.md": "- Same.\n", "changelog.d/b.md": "- **4.37 only**: Same.\n"},
                      {"changelog.d/a.md": "- Same.\n", "CHANGELOG.md": START.replace("Unreleased\n", "Unreleased\n\n- Same.\n")}):
            cut = self.commit(files)
            before = (self.root / "CHANGELOG.md").read_text()
            with self.assertRaisesRegex(changelog.Refused, r"more than once:\n- Same\.$"):
                changelog.section(self.root, {"4.37-0.19": cut})
            self.assertEqual(((self.root / "CHANGELOG.md").read_text(), self.git("status", "--short")), (before, ""))
            self.git("rm", "-q", "-r", "changelog.d")
            self.commit({"CHANGELOG.md": START})
        # In a file of another name on each line.
        cut, old = self.branch("one", "main", {"changelog.d/a.md": "- Same.\n"}), self.branch("two", "main", {"changelog.d/b.md": "- Same.\n"})
        with self.assertRaisesRegex(changelog.Refused, r"in different places.*:\n- Same\.$"):
            changelog.section(self.root, {"4.37-0.19": cut, "4.36-0.19": old})

    def test_a_file_that_nobody_has_committed_keeps_its_own(self) -> None:
        cut = self.commit({"changelog.d/a.md": "- A.\n", "changelog.d/x.md": "- X.\n"})
        (self.root / "changelog.d/x.md").write_text("- Something else.\n")
        changelog.section(self.root, {"4.37-0.19": cut})
        self.assertEqual((self.left(), (self.root / "changelog.d/x.md").read_text()), (["x.md"], "- Something else.\n"))

    def test_a_release_of_fixes_alone(self) -> None:
        first = self.commit({"changelog.d/a.md": "- A.\n", "changelog.d/one.md": "- **4.37 only**: One.\n", "CHANGELOG.md": START.replace("Unreleased\n", "Unreleased\n\n- First.\n")})
        self.git("checkout", "-q", "-b", "source-19")
        self.release(v4_37=first)
        source = self.git("rev-parse", "HEAD")
        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", "x", "source-19")
        self.commit({"changelog.d/later.md": "- Later.\n"})
        before = (self.root / "CHANGELOG.md").read_text()
        # From the commit before the section, which still has the entries of 0.19.
        fixes = self.branch("wrong", first, {"changelog.d/b.md": "- B.\n"})
        self.git("checkout", "-q", "main")
        with self.assertRaisesRegex(changelog.Refused, r"has these already.*\n- First\.\n- A\.\n- \*\*4\.37 only\*\*: One\.$"):
            changelog.section(self.root, {"4.37-0.20": fixes})
        self.assertEqual(((self.root / "CHANGELOG.md").read_text(), self.left()), (before, ["later.md"]))
        # From the release's own.
        fixes = self.branch("source-20", source, {"changelog.d/b.md": "- B.\n"})
        text = self.release_as("4.37-0.20", fixes)
        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "-m", "x", "source-20")
        self.assertEqual(((self.root / "CHANGELOG.md").read_text(), self.left()), (text, ["later.md"]))
        self.assertEqual(text, before.replace("## 4.37-0.19", "## 4.37-0.20\n\n- B.\n\n## 4.37-0.19"))

    def test_what_is_refused(self) -> None:
        def refused(why: str, **commits: str) -> None:
            before = (self.root / "CHANGELOG.md").read_text(), self.left()
            with self.assertRaisesRegex(changelog.Refused, why):
                self.release(**commits)
            self.assertEqual(before, ((self.root / "CHANGELOG.md").read_text(), self.left()))

        refused("no entry", v4_37="main")
        refused("git ls-tree|git show", v4_37="nowhere")
        for text, why in (("Fast.\n", "x.md: not an entry"), ("# X\n- Fast.\n", "x.md: not an entry"), ("  - Fast.\n", "x.md: not an entry"), ("\n", "x.md: no entry"), ("- \n", "x.md: not an entry")):
            refused(why, v4_37=self.commit({"changelog.d/x.md": text}))
        self.release(v4_37=self.commit({"changelog.d/x.md": "- Fast.\n"}))
        refused("has a section 4.37-0.19 already", v4_37=self.commit({"changelog.d/y.md": "- Again.\n"}))
        good = self.commit({"changelog.d/y.md": "- Again.\n"})
        (self.root / "changelog.d/y.md").write_text("Again.\n")
        refused("y.md: not an entry", v4_38=good)
        (self.root / "changelog.d/y.md").write_text("- Again.\n")
        refused("not a file of entries", v4_38=self.commit({"changelog.d/z.txt": "- Fast.\n"}))

    def test_the_repository_s_files(self) -> None:
        for path in (HERE.parent / "changelog.d").glob("*"):
            self.assertEqual(path.suffix, ".md", path)
            changelog.entries(path.name, path.read_text())


if __name__ == "__main__":
    unittest.main()
