# `leap succinct`

The command that makes claims. Its user is a coding agent: it names theorems, modules or files, and gets one claim file, the edits to make, and errors it can act on. It never meets publications, trees, attaching or composing.

## Commands

```sh
leap succinct prove --theorem Crypto.main --module MyProject.Merkle -o proofs/crypto.vclaim
leap succinct prove --file MyProject/Merkle.lean --exclude Merkle.slow -o proofs/merkle.vclaim --dry-run
leap succinct prove --module MyProject.Big -o proofs/big.vclaim --gpu HOST
leap succinct prove --theorem Crypto.main -o proofs/main.vclaim --zk
leap succinct prove --theorem Crypto.main --assume Crypto.hardness -o proofs/main.vclaim
leap succinct open --theorem Crypto.main -o proofs/main.vclaim [--zk]
```

**Selecting.** `--theorem`, `--module` and `--file` can be repeated and mixed. A module or file stands for the theorems written in it, private ones too, but not for definitions, instances or what Lean generates. `--exclude` takes a theorem or module out of the selection. It doesn't take it out of the proof: if a selected theorem uses an excluded one, that one is still proved, just not in the claim. Every selector must match something, or the command fails with the closest names.

**`prove`** builds the selected modules, proves what is new, and writes one claim with exactly the selected theorems. Theorems whose proofs are already claims are used as they are, also under a new name.

**`open`** writes a claim from what this project has already proved. It neither builds nor proves, so it also restores a lost claim whose absence breaks the build. If several statements were proved under one name, it takes the one that was selected last. The next build compares the statements. If something isn't proved yet, it prints the `prove` command that would do it.

**`--dry-run`** reports everything except the proof. It plans the proof, so it needs the same machine: Linux with systemd and 10 GB of available memory. It changes nothing that later runs depend on. What it works out is kept as unfinished work, and the run itself uses it. **`--json`** gives any report as one JSON object, with progress on stderr.

**`--gpu HOST`** has the proving step done on another machine, see [below](#proving-on-a-gpu). **`--zk`** makes a [zero-knowledge claim](#zero-knowledge-claims), and **`--assume NAME`** [proves an implication](#from-another-theorem). There are no other options: memory, threads and batch sizes are chosen by the tool.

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
| a theorem is proved by a zero-knowledge claim, and the new claim is not to be one | which theorem, and that `--zk` or `--assume` helps |
| an assumed theorem cannot be a hypothesis | why, with the path from the selected theorem to it |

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
- `proofs/hidden` is there once a [zero-knowledge claim](#zero-knowledge-claims) was made from them.
- `runs/NNNN.json` records what each run was asked for, from which sources and claims. `open` looks there first, and then into the proofs for theorems that nobody selected. The records are versioned and have no absolute paths, so proving on another machine can be added later.
- `unfinished/` is the work of interrupted runs, by the proof they go on from and what they prove. It can be thrown away. Nothing of a run is among the finished proofs before all of it is proved and leap's kernel has taken the claim, so a dry run or a failed run takes nothing away from others. Once another run has finished first, nobody can use the work, because vlean binds it to the proof it goes on from. The command says so before it starts to prove.

Where users download vlean and Mathlib's proof is open. Both are put into the cache folder by hand, as `vlean` and `Mathlib.vlean`.

## How a run works

1. Find the modules that can have the selected theorems, and build them with `leap build`.
2. Have the elaborator tell where their declarations are written, and pick the theorems.
3. Walk what they rest on in the built environment: other axioms, theorems that claims prove, helpers.
4. Write the kernel export of the selected theorems. A theorem that a claim proves is in it without a proof.
5. `vlean attach` the claims whose theorems this project has not taken in yet. Each theorem is taken once, by its place in a claim (`--take CLAIM I,J`): from one that is no zero-knowledge claim if there is such, and then from the one that permits the fewest axioms. The claims are passed on as they are. Their text comes from the build, not from the claim files.
6. `vlean plan`, which finds what is new and what can't be proved. Then `vlean prove`, and `vlean aggregate` with the proof it goes on from.
7. `vlean open` by the hashes of the statements, or `vlean seal` for a zero-knowledge claim. leap's verifier checks the result, and its kernel takes it for each theorem of the build.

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

## From another theorem

With `--assume A`, the claim for `B : Q` proves `P → Q` instead, where `P` is what `A` states. In the source, `vlean_verify "b.vclaim" using A` states `B._given : P → Q`, takes the claim for its proof, and proves `B` by `B._given A`. The claim says nothing about `A`: not its name, nor how it is proved. It stays good when `A` gets another proof, and is no longer good when `A` states something else. `#print axioms B` lists what `A` rests on as well.

leap makes the new proof from the one in the build. Every use of `A` becomes the hypothesis. A theorem between `B` and `A` becomes a lemma inside of the proof, once for each choice of its universes, so nothing has to be written differently. The edits name `A` from the root, as `_root_.A`: in a namespace, a shorter name can be another theorem. The same command after the edits finds `B._given` and its claim, and has nothing to prove. Refused, with the path to the reason:

- **a definition that rests on `A`**, for example a number with `A` as the proof of its property. With a hypothesis in the place of `A` it would be another definition.
- **a statement of `B` that rests on `A`**, for the same reason.
- **an `A` with universe parameters.** A hypothesis is about one universe. A theorem that states the case in question can be assumed instead.
- **an `A` that `B` does not use**, or only by way of a claim.

## Zero-knowledge claims

An ordinary claim is short, but it is not made to hide anything: it shows where in the project's proofs a theorem is, which axioms its proof uses, and hashes of helpers next to it, which can be guessed. With `--zk`, a claim shows its statements, and that they have proofs.

- **Axioms.** The claim permits all three standard axioms, whichever the proofs use. `#print axioms` lists all three.
- **Several theorems in one claim** can only be used together: who gets the claim sees all of its statements. To share one alone, make a claim for it alone.
- **Building on zero-knowledge claims.** Their theorems are used like any others, also in another project that has nothing but the published sources and claims. The new claim is complete by itself. Whether it shows which claims it builds on depends on the proof system, see below: either it has a copy of each, once, and **everybody who has it can see which claims those are**, or it has one proof that hides them. The report names the theorems that it builds on (`buildsOn`), and those that the file shows (`cites`). Sources that are published with it show by their imports what they use. To show none either way, use `--assume`: then the claim has the statement of the assumed theorem for a hypothesis, and the source says which theorem stands for it.
- **Ordinary claims** in the project are taken into the proof, and nobody can see that they were. The other way round it is impossible: what builds on a zero-knowledge claim is one itself. So `prove` without `--zk` refuses.
- **The project's proofs.** A proof that assumes the theorems of such claims is not kept in `proofs/`, because everything proved on top would assume them as well. Each run assumes only what its theorems use. `open` can therefore not restore such a claim: make it again by `prove`. A run whose claim assumes nothing is kept like any other, also when it took in ordinary claims, and `open --zk` restores its claim.
- **No ordinary claims beside them.** An ordinary claim has a hash of everything that the project has proved so far, and by that somebody can check a guess of what was to stay hidden. So once a zero-knowledge claim was made from the proofs in `proofs/`, both commands refuse to make an ordinary one from them or from what goes on from them, whatever it is for. The file `proofs/hidden` says so, and how many proofs there were before. It is on the disk before the first proof that has to stay hidden is among them, so an interrupted run leaves none without it. `open --zk` puts it there as well, also for a theorem that was proved for an ordinary claim. If there were proofs before, every report of a zero-knowledge claim says that ordinary claims made until then have a hash of those. Neither puts an ordinary claim in the place of a zero-knowledge one, nor builds one on top of it. leap also checks what vlean wrote: with `--zk`, a claim that is no zero-knowledge one or permits fewer axioms is refused.
- **`--gpu HOST`** sends the machine everything, also with `--zk`. Zero knowledge is towards those who get the claim.

The file has one part for each claim, and the last one is what it is for. A part lists the theorems it assumes and those it states, each by its hashes and permitted axioms, and has one proof for them. An assumption is proved by the first part before it that states exactly this. leap-claim-verifier checks all of it before leap-kernel gets a yes: every proof, that nothing is assumed that is not proved in the file, and that no part is there for nothing. A file has at most 64 MB, and a part at most 64 theorems. leap-kernel knows nothing of this. To it, the permitted axioms are those of the proof, as with every claim.

vlean numbers the proof systems for these claims, and `leap-claim-verifier --releases` lists those it takes. Number 2 proves recursively that the claims it builds on hold, and so hides them: its files have one part that assumes nothing, and the same size up to their statements. Number 1 hides the proofs alone, and its files have a part for each claim. Both are vlean's draft, which is not reviewed, and are behind the feature `draft-release`. Number 0 is a stand-in for tests that hides nothing. It is behind the feature `clear-release`, and `release/verifier-keys.py` refuses to package a verifier with it. What a build makes of a claim with a proof system that is not released is not cached, because a build with another verifier must not take it over: the module is built again each time. `leap/succinct-zk-regress.sh` tests everything else by it.

## Left out

- Choosing or renting a machine.
- Lean versions other than 4.36.
- Applying the edits.
