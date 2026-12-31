# `leap succinct`

The command that makes claims. Its user is a coding agent: it names theorems, modules or files, and gets one claim file, the edits to make, and errors it can act on. It never meets publications, trees, attaching or composing.

## Commands

```sh
leap succinct prove --theorem Crypto.main --module MyProject.Merkle -o proofs/crypto.vclaim
leap succinct prove --file MyProject/Merkle.lean --exclude Merkle.slow -o proofs/merkle.vclaim --dry-run
leap succinct prove --module MyProject.Big -o proofs/big.vclaim --gpu HOST
leap succinct open --theorem Crypto.main -o proofs/main.vclaim
```

**Selecting.** `--theorem`, `--module` and `--file` can be repeated and mixed. A module or file stands for the theorems written in it, private ones too, but not for definitions, instances or what Lean generates. `--exclude` takes a theorem or module out of the selection. It doesn't take it out of the proof: if a selected theorem uses an excluded one, that one is still proved, just not in the claim. Every selector must match something, or the command fails with the closest names.

**`prove`** builds the selected modules, proves what is new, and writes one claim with exactly the selected theorems. Theorems whose proofs are already claims are used as they are, also under a new name.

**`open`** writes a claim from what this project has already proved. It neither builds nor proves, so it also restores a lost claim whose absence breaks the build. If several statements were proved under one name, it takes the one that was selected last. The next build compares the statements. If something isn't proved yet, it prints the `prove` command that would do it.

**`--dry-run`** reports everything except the proof. It plans the proof, so it needs the same machine: Linux with systemd and 10 GB of available memory. It changes nothing that later runs depend on. What it works out is kept as unfinished work, and the run itself uses it. **`--json`** gives any report as one JSON object, with progress on stderr.

**`--gpu HOST`** has the proving step done on another machine, see [below](#proving-on-a-gpu). There are no other options: memory, threads and batch sizes are chosen by the tool.

**An existing file at `-o`** is replaced only if the new claim still has every theorem of the old one, by name. Private theorems of one name in different modules are different ones. A theorem whose statement changed can be proved again to the same path. Otherwise the command names what would be lost and asks for another path. A claim can be the only proof left of a theorem. The file is written once leap's kernel has taken the finished claim for a proof of each selected theorem, as the build has them, on the same path as in `leap build`. What vlean says about the statements is not enough for that, because a claim of another statement is as valid. If somebody else has changed the file at `-o` meanwhile, it is left alone.

## The report

For each selected theorem: its name, file, line, axioms, and what happens to its proof. That is an edit, a change by hand with the reason, or nothing because it is a claim already. Nothing selected is left out silently, and which theorems need a change by hand is known before proving starts.

An edit replaces everything after the statement, with its `where` and `termination_by`. The statement stays as written. An edit has the byte range, the new text and the SHA-256 of the file it applies to. Offsets count the bytes of the file, whatever its line endings. The missing `import VLean` is an edit too. A run is refused when a source changes while it works.

Three kinds of theorems are changed by hand: those in a `mutual` block, those with an attribute that translates the proof (`to_additive`), and those that a macro writes, unless the macro expands to this one declaration, as `lemma` does. Otherwise it can use the same proof for something else.

The places come from leap's own elaborator. It takes the file once more, with the tactic proofs left out, so notations and macros of the file are understood.

The report also lists declarations that are perhaps unused once the proofs are replaced. Neither the constants that the kernel sees nor any source in the project's folder names them otherwise. An instance, or a declaration with an attribute, is never listed, because Lean can use it without naming it. They are candidates: a build after each removal decides.

## Errors

Each says what is wrong, where, and what to run next. JSON errors have a stable code. The exit status is 1 for a refusal and 2 for wrong usage.

| Situation | What it says |
| --- | --- |
| a proof uses `sorry`, `native_decide` or an own axiom | the path from the selected theorem to it |
| vlean can't prove a declaration | its name, and which selected theorems need it |
| a claim is missing or doesn't match its statement | leap's own error, then `open`, or bringing back the original proof |
| the project doesn't build | leap's own errors |
| another run is active in this project | its process |
| a source starts with `#lang` | to remove the line: as in stock Lake, a build does not see the imports after it, so the file cannot import `VLean` |
| not enough memory | how much is needed and available |
| the machine of `--gpu` can't be reached, isn't set up, or has another proof of Mathlib | which of these, and the command that helps |
| the connection to it is lost | that the same command goes on |

A run that was interrupted goes on when the same command is given again.

## Where state lives

| What | Where | If deleted |
| --- | --- | --- |
| Claims | where the caller says, committed with the sources | `open` restores them from the project's proofs |
| What this project has proved | `.lake/succinct/` | later runs prove again what no claim covers |
| Mathlib's published proof, its index, and vlean itself | `~/.cache/leap/succinct/v4.36.0/` | has to be installed again |

`leap clean` leaves `.lake/succinct/` alone, because proofs can take hours, and `leap cache clean` leaves the installed files alone. After a fresh clone, the claims in the repository are enough to continue. If both the claim and `.lake/succinct/` are gone, only the original proof helps, so the skill tells agents to commit it before replacing it.

In `.lake/succinct/`:

- `proofs/NNNN.vlean` are the finished proofs. Each goes on from the one before it and the first from Mathlib's, so all are needed. A gap, or a file that does not go on from the one before, is refused.
- `runs/NNNN.json` records what each run was asked for, from which sources and claims. `open` looks there first, and then into the proofs for theorems that nobody selected. The records are versioned and have no absolute paths, so proving on another machine can be added later.
- `unfinished/` is the work of interrupted runs, by the proof they go on from and what they prove. It can be thrown away. Nothing of a run is among the finished proofs before all of it is proved and leap's kernel has taken the claim, so a dry run or a failed run takes nothing away from others. Once another run has finished first, nobody can use the work, because vlean binds it to the proof it goes on from. The command says so before it starts to prove.

Where users download vlean and Mathlib's proof is open. Both are put into the cache folder by hand, as `vlean` and `Mathlib.vlean`.

## How a run works

1. Find the modules that can have the selected theorems, and build them with `leap build`.
2. Have the elaborator tell where their declarations are written, and pick the theorems.
3. Walk what they rest on in the built environment: other axioms, theorems that claims prove, helpers.
4. Write the kernel export of the selected theorems. A theorem that a claim proves is in it without a proof.
5. `vlean attach` the claims whose theorems this project has not taken in yet, each theorem once, from the claim that permits the fewest axioms. Their text comes from the build, not from the claim files.
6. `vlean plan`, which finds what is new and what can't be proved. Then `vlean prove`, and `vlean aggregate` with the proof it goes on from.
7. `vlean open` by the hashes of the statements. leap's verifier checks the result, and its kernel takes it for each theorem of the build.

Mathlib's proof is the starting point for every project, with or without Mathlib, because it covers Lean's own library.

## Proving on a GPU

With `--gpu HOST`, `vlean prove` runs on the machine that `ssh HOST` reaches, on its GPU. Every other step stays here: the build, the plan, putting the proofs together, the claim and its check. Without the option nothing leaves the computer. leap never chooses a machine by itself, and never falls back to the CPU.

**When it is worth it.** For large jobs, which take hours on a CPU. The machine has to be there and set up, and files go back and forth. For a few small theorems the CPU is simpler and faster: the machine alone reads Mathlib's proof twice, for half a minute in all.

**Setting up.** vlean has a script for it, `scripts/gpu/setup.sh`, which runs on the machine: Ubuntu 24.04 or newer on x86-64, with an NVIDIA GPU and its driver of version 580 or newer, and root or sudo without a password. leap's errors have the whole command, for a new machine and for one with another version. `ssh HOST` has to work without a question. Before leap builds anything, it asks the machine whether it is ready and has the same proof of Mathlib. `--dry-run` reports the answer.

**What goes to the machine.** The kernel export, which has the statements and proofs of the selected theorems and of everything they rest on, and the project's own proofs that the new one builds on. No source, no claim and nothing else of the project. Mathlib's proof is there already. leap deletes its folder on the machine, `vlean-gpu/jobs/JOB`, once the proof has arrived. JOB is a name of its own for each job of each checkout, and is kept in the job's folder in `unfinished/`.

**Interruptions.** vlean's work on the machine does not end with the connection or with leap. The same command goes on: it sends the rest of an upload, waits for a proof that is still running, and fetches the rest of a finished one. Files are compared by SHA-256 before they are used. The same command with another HOST starts there from the beginning, unless the proof has arrived already. leap does not ask the first machine then, and says how to delete what is left there. To give up instead, there is a command that stops the work, which leap prints when it starts.

**Trust.** Nothing that comes back is trusted. The extension takes the same way as one made here: `vlean aggregate`, `vlean open`, leap's verifier, and leap's kernel for each theorem of the build. Only then is it among the project's finished proofs. A machine that returns something wrong costs time, but no wrong claim is written, and leap says what to delete to have it proved again. It does learn what the export says.

leap needs of the machine: `ssh`, a shell, and the usual tools for files with `sha256sum`. vlean's command there has this interface, all paths from the login's home folder:

```sh
vlean-gpu/prove --ready                     # {"library": ROOT, "device": NAME}, or exit status 1 and the reason on stderr
vlean-gpu/prove EXPORT --initial FROM [--base FILE]... --work-dir DIR -o EXTENSION
vlean-gpu/prove --stop DIR
```

FROM is `vlean-gpu/Mathlib.vlean` or a file that leap uploaded. A second start with the same DIR waits for the first. `leap/succinct-gpu-regress.sh` tests leap's side with a stand-in for this command that proves on the CPU, behind an ssh server of its own.

## Left out

- Choosing or renting a machine.
- Lean versions other than 4.36.
- Applying the edits.
