---
name: leap-succinct
description: Replace the proofs of theorems in a Lean 4 project by succinct claims with `leap succinct`. Use when asked to make a theorem, module or file succinct, to shorten or hide long proofs behind a `.vclaim` file, to use `vlean_verify` or `succinct theorem`, to restore a missing or outdated claim, or to fix a build error about a claim.
---

# Succinct proofs with leap

A **claim** (`.vclaim`, about 450 KB) shows that theorems have proofs that Lean's kernel accepts, without the proofs. A claim stands where the proof would:

```lean
import VLean

theorem main : Statement := by
  vlean_verify "../proofs/main.vclaim"
```

The path starts at the folder of the source file. `leap build` checks the claim against the statement and every definition it rests on. The theorem then relies on the axiom `VLean.sound`, and Lean's own kernel does not accept it: such a project builds with leap only. leap brings the module `VLean` along, so the lakefile needs nothing. The soundness proof of leap's kernel does not cover a build with a claim in it, nor the ordinary theorems of such a build: tell a user who relies on that proof.

## Making theorems succinct

1. **Commit first**, with the original proofs. They are the way back if a statement changes later.
2. See what would happen. This proves nothing new, but it needs the same machine:

   ```sh
   leap succinct prove --theorem My.main --module MyProject.Merkle -o proofs/merkle.vclaim --dry-run
   ```

3. Run the same command without `--dry-run`. It builds the modules, proves what is new and writes the claim. It never changes a source. A few small theorems take under a minute, long proofs can take hours, so run it in the background. If it is interrupted, the same command goes on.
4. Make the edits that it lists: a claim replaces everything after the statement, with its comments, `where` and `termination_by`. Add a plain `import VLean` after the other imports, also in a file that starts with `module`. Then run `leap build`. `#print axioms NAME` lists `VLean.sound` for a theorem that rests on a claim.
5. Commit the sources with the claim.

Put related theorems into one claim: they share one proof, and the file hardly grows. Theorems that are used by selected ones do not have to be selected. They are proved along.

**Large jobs.** Proofs that would take hours can be made on a machine with a GPU: `--gpu HOST`, where `ssh HOST` works without a question. Add `--dry-run` first: the report says whether the machine is ready (`gpu` in the JSON), and if it isn't set up, the command for that. Everything but the proving still happens here, so this computer needs its 10 GB of memory too. For a few small theorems leave it out: the CPU is simpler and faster. If the connection is lost, give the same command again: the machine has gone on meanwhile. **Ask the user before you use a machine:** the kernel export goes there, with the statements and proofs of the selected theorems and of all they rest on, and the project's proofs so far. No sources go there. What comes back is checked here as always.

**Hiding proofs.** An ordinary claim is short but hides nothing on purpose. With `--zk`, a claim shows its statements and that they have proofs, and permits all three standard axioms whichever the proofs use. In the JSON, `claim.buildsOn` names the theorems of other zero-knowledge claims that it builds on, and `claim.cites` those that everybody can see in the file. Tell the user if `cites` is not empty. What builds on a zero-knowledge claim needs `--zk` too, and so does everything else in a project that has made one: an ordinary claim has a hash of all the project's proofs. Publish the sources without the helpers and old proofs, and remember that version control still has them.

**From another theorem.** `--assume NAME` makes the claim independent of how NAME is proved: it proves that NAME's statement implies the selected ones. The edits then say `vlean_verify "FILE.vclaim" using NAME`. Use it when NAME will get another proof later, or when a `--zk` claim should not have NAME's claim in it.

**Selecting.** `--theorem FULL.NAME`, `--module MODULE` and `--file FILE` can be repeated and mixed. A module or file stands for the theorems written in it, private ones too. Definitions and instances stay in the source. `--exclude NAME` takes a theorem or module out. If two modules have private theorems of one name, the refusal lists their whole names, such as `_private.My.Module.0.helper`. Select by those, also with `open`.

**Editing by script.** With `--json`, `edits` has each change as `file`, `start`, `end` (UTF-8 byte offsets) and `replacement`, for the file with the checksum `sha256`. Within a file they are ordered from the end to the start, so apply them in the order given:

```python
import hashlib, json, pathlib
edits = json.load(open("report.json"))["edits"]
for e in edits:
    assert hashlib.sha256(pathlib.Path(e["file"]).read_bytes()).hexdigest() == e["sha256"], e["file"] + " has changed"
for e in edits:
    path = pathlib.Path(e["file"])
    text = path.read_bytes()
    path.write_bytes(text[:e["start"]] + e["replacement"].encode() + text[e["end"]:])
```

The rest of the report: `theorems` has every selected theorem with its `axioms` (`null` in a dry run), `using` (the assumed theorems that its new proof names) and `status`, which is `edit`, `byHand` (with the `reason`) or `alreadyClaimed`. `possiblyUnused` has helpers that can perhaps go, `claim` the file that was written (`null` in a dry run), `declarations` how many were reused and how many are new, and `notes` remarks such as an excluded theorem that is proved anyway.

**Helpers.** The command lists declarations that nothing names any more once the proofs are replaced. It has looked at all sources in the project's folder, but not at other projects, and a tactic can use something that no source names. So remove them one at a time and build everything after each.

## When something changes

- **A new theorem that uses succinct ones:** run `prove` for it. What claims prove already is used as it is.
- **A theorem is renamed or moved:** nothing to do. A claim proves its statement under any name.
- **A statement or a definition it uses changes:** the claim no longer fits, and the build says that it proves a different statement. Bring back the original proof from version control, make it work again, build, and commit that: it is the proof to go back to next time. Then run `prove` again with the same `-o`. The outdated claim can stay there until the new one replaces it.
- **More theorems for an existing claim file:** select the old ones too. The command refuses to write a claim that would lose a theorem, and names those that are missing.
- **A claim file is lost:** `leap succinct open --theorem NAME… -o FILE.vclaim` writes it again from the project's proofs in `.lake/succinct`, without building, for the statement that was selected last. For a zero-knowledge claim add `--zk`. One that builds on others is not kept: bring back the original proof and run `prove --zk` again. The next `leap build` compares it with the sources. Search all sources for the file's name first to find its theorems: the build stops at the first file and does not report the later ones. If those are gone too, take the file or the original proof from version control.

`leap clean` keeps `.lake/succinct`. Do not delete it: later runs start from it, and it can hold hours of work. After a fresh clone the committed claims are enough to go on.

## Errors

Errors say what to do. With `--json`, stdout is `{"error": {"code", "message", "names"}}`. Exit status 1 is a refusal, 2 a wrong command.

| `code` | Meaning |
| --- | --- |
| `selection` | A selector matches nothing, or something that is no theorem, or a file that starts with `#lang`: remove that line |
| `changed`, `output` | A source, or the file at `-o`, changed while the command ran. The proofs are kept: run it again |
| `build` | The project does not build. Fix that first. A claim that is missing breaks the build: restore it by `open` |
| `axiom` | A proof uses `sorry`, `native_decide` or an axiom of the project. The message has the path to it |
| `unprovable` | vlean cannot prove a declaration that a selected theorem needs. Exclude that theorem, or change the proof |
| `leanVersion` | A selected theorem or its proof rests on a definition that vlean has built in and that this version of Lean has changed. Find the theorem by a dry run of each, and exclude it or prove it without that definition, for example without `omega` |
| `assumption` | A theorem of `--assume` cannot be a hypothesis of a selected one, or is not used by any. The message says why. Leave it out |
| `sealed` | An ordinary claim would build on a zero-knowledge one, or replace one, or show more of a proof that was made for one. Add `--zk`, or do what the message says |
| `wouldLoseTheorems` | The file at `-o` proves more than the new claim would. Use another path, or select those theorems too |
| `notProved` | `open` has no proof of the theorem. The message has the `prove` command |
| `busy` | Another run works in this project |
| `memory`, `setup` | The machine lacks something: Linux with systemd, 10 GB of available memory, and vlean's files in `~/.cache/leap/succinct` |
| `gpu` | The machine of `--gpu` cannot be reached, is not ready, or the connection was lost. The message has the command that helps, or says to run the same one again |
| `prover` | vlean failed, or leap does not accept what it made. The message names the log |
| `state` | `.lake/succinct` is incomplete or damaged. Move it away: the next run takes in the project's claims and proves the rest again |

Claims permit only the axioms `propext`, `Classical.choice` and `Quot.sound`. vlean is made for Lean 4.36: no claim can prove a statement that rests on one of the definitions it has built in, such as `Nat.gcd` or `String`, where this version of Lean defines it differently. The error names the definition.
