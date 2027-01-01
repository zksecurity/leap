# When does the kernel soundness argument apply to Leap?

The typed checking engine in `leap-kernel` targets Lean 4.37. Lean 4.36.0 checks the proof of its soundness and consistency (`Leap.Statement.kernel_sound`, `Leap.Statement.kernel_consistent`, and their `MultiProcess` companions), with zero admitted proof steps (`sorryAx`) anywhere in the proof library.

In a [covered history](#which-histories-are-covered), every safe declaration the kernel [accepts](#what-a-successful-check-means) follows Lean's typing rules as formalized in [metalean](https://github.com/intgrah/metalean). If its only safe axioms are Lean's standard ones, the proof gives a set-theoretic model in which every proposition proved in that environment is true. Both whole-environment and partial consistency assume Metalean's strictly increasing infinite sequence of inaccessible cardinals.

**This page makes no claim that a released Leap executable is verified.** The proof covers the Rust source as translated by Charon and Aeneas under the trusted base and host, caller, and artifact-provenance rules below (translation and `rustc` compilation are trusted, not proved).

As a deliberate prioritization, the standalone `lean4export` NDJSON reader and export checking path sit outside the proof because we verified the typed kernel interface used by the Leap toolchain first (whereas `con-leche`, `con-ron`, `con-agua`, and `con-panqueque` verify their `lean4export` parser over the input bytes, with file reading and worker scheduling assumed or left to a small trusted driver or harness).

Leap's elaborator, error recovery, unsafe and partial definitions, completeness, performance, termination, and release-binary matching also sit outside scope.

Applying the proof requires answering two independent questions:

1. Does the formal proof establish the result for every execution allowed by its model?
2. Does the program we ship actually run within that model?

## Which histories are covered

A kernel state is called an *input*. One of the following rules must hold for the entire [session](refinement/src/LeapRefinement/Statement/Runs.lean) or [family of processes](refinement/src/LeapRefinement/Statement/MultiProcessSoundness.lean), including every process that produced a reused module section or snapshot.

- **Vlean stays off.** Every call that creates an input or loads a mapped snapshot selects off, even if it fails, panics or never returns. Thawing a frozen input preserves its mode.
- **No input records `VLean.sound`.** Modes may be mixed across inputs and processes. Look in the kernel's full declaration table, including entries the current module cannot see. No declaration of any kind may have the exact two-part name `VLean.sound`. For one session, check every state visible through the API. For a family, check each process after every call that returns, including errors, before any later removal of an input or rollback. Temporary changes inside a call are outside this test.

A refusal that leaves no entry is allowed. If `declare` records `VLean.sound` and returns `Ok`, the second rule already fails, even if `flush` later rejects the declaration or a rollback removes it. A process with vlean off cannot restore coverage by reusing a cache from a process that had vlean on and recorded the name.

A worker checking a job without a certificate cannot contact the external verifier, even if the worker panics. The [host model](refinement/src/LeapRefinement/Statement/PureHost.lean) allows any result of the expected type when opening a connection, exchanging a request or finishing a session. The proof assumes nothing about the verifier's answers. Outside both rules it gives no guarantee, even if no certified theorem remains.

## What a successful check means

In a [single session](refinement/src/LeapRefinement/Statement/Soundness.lean), a successful `declare` leaves a fresh declaration pending. It becomes **settled** on the next successful `flush`, query, `checkpoint` or matching `commitCheckpoint` on that input. Even an equality query returning `false` counts. A successful rollback restores the saved list. A duplicate adds no entry. The [multi-process rules](refinement/src/LeapRefinement/Statement/MultiProcessSoundness.lean) also account for module boundaries, bootstrap writes, imports and inherited snapshots.

At each prefix of the call history, each input has a well-formed metalean environment. For each settled safe declaration on that input, [`Declared`](refinement/src/LeapRefinement/Statement/Realizes.lean) reads the submitted types and any values in the resulting environment. The soundness theorem preserves entry order. The separate [predecessor typing theorem](refinement/layered/Layered/Theorem.lean) gives each fresh safe axiom, definition, theorem and opaque constant a typed reading of its type and any body using only earlier declarations. It covers the order within a single flush. Inductive declarations and quotients still use their ordinary [realization](refinement/src/LeapRefinement/Statement/Realizes.lean), so a constructor type can refer to its own block. A duplicate adds no new step.

Like consistency, this result holds for some valid interpretation of the handles. The [multi-process theorem](refinement/layered/Layered/MultiProcessTheorem.lean) also chooses import renamings. Neither theorem requires those choices to be unique or to match the witnesses of another theorem.

### Inspections

Inspections read kernel state. [`nameKey`, `getLevel` and `getNode`](refinement/src/LeapRefinement/Statement/Reading.lean) agree with the meanings of their handles.

A successful [`getDecl`](refinement/src/LeapRefinement/Statement/AnswerHolds.lean) returns a decodable row with the requested name. From that point until rollback, if the name resolves in the environment, the row must match its role. This includes safe recursors. For a primary name of a settled unsafe or partial declaration, the row must carry an unsafe or partial flag. This flag guarantee does not extend to generated recursors of unsafe blocks. The theorem gives no comparable answer guarantee for misses or the other seven inspection operations.

### Consistency of part of an environment

A [dependency-closed part](refinement/src/LeapRefinement/Statement/Soundness.lean) keeps declarations in order, includes the dependencies of its safe declarations and retains every declaration with a signature name among the 25 [built-in names](refinement/theory/Model/Host.lean), even if unused. In a [multi-process run](refinement/src/LeapRefinement/Statement/MultiProcessSoundness.lean), keeping the quotient type also requires every block declaring `Eq` or a copy of `Eq`.

[`StandardAxioms`](refinement/src/LeapRefinement/Statement/Soundness.lean) requires each safe axiom to be `propext`, `Classical.choice` or `Quot.sound` with the specified number of universe parameters and the exact type tree for those parameters. Here `Quot.sound` uses `Eq.{u}`. If the required built-ins force a nonstandard safe axiom, no part qualifies.

Both consistency results assume a strictly increasing infinite sequence of inaccessible cardinals. Under this assumption, `kernel_sound` gives a consistent environment for each qualifying part, even if other declarations use `sorryAx`. When the entire settled list meets the axiom condition, `kernel_consistent` rules out a closed proof of `∀ P : Prop, P` and supplies a set-theoretic model in which all derivable closed typing and equality judgments hold.

### Query contexts

For the [query guarantees](refinement/src/LeapRefinement/Statement/AnswerHolds.lean), removing the requested number of outer binders must give a well-formed context. Successful inference establishes typing of the body. Given a typed reading of the input body, successful weak-head reduction returns a body definitionally equal to it at that type. For a positive equality answer, both operands must have the requested binders. Only the first supplies the context. If both bodies have typed readings at a common type in that context, they are definitionally equal at that type. A negative answer or refusal does not prove that equality or typing is impossible.

### Error recovery and replacement axioms

A build may continue after the kernel rejects a proof. [Recovery](../../leap/src/kernel/worker.rs) can discard the rejected body and install a named axiom instead, which downstream theorems may then depend on. Suppressing a refusal diagnostic still fails a source build and prevents Leap from publishing an artifact, but Lean code can let a module build by catching a refusal exception or clearing the logged error (as `#guard_msgs` does when expecting an error).

If recovery keeps a refused declaration in the environment, it is exported as a replacement axiom. A successful build alone therefore cannot show that every proof was accepted: inspect a theorem's dependencies with `#print axioms` in the environment you intend to use.

For example, in [caught_kernel_refusal_use.lean](../../leap/tests/fixtures/caught_kernel_refusal_use.lean), `kernelProbeBad` depends on an axiom of its own name, while `flippedRetried` has no axiom dependencies. See [production applicability](../../lab/ideas/kernel-soundness/production-applicability.md#6-what-each-result-means) for build-reporting paths and the [changelog](../../CHANGELOG.md) for recovery-budget differences from stock Lean.

### Multi-process builds

The [multi-process theorems](refinement/layered/Layered/MultiProcessTheorem.lean) require an [acyclic record of producers](refinement/src/LeapRefinement/Statement/MultiProcessAPI.lean) running the same build. Each successful import must match the bytes and hash of a committed section. Each successful snapshot load must match the bytes of an earlier write, with no external modification of the staging file before rename.

Soundness, consistency and predecessor typing each allow a BLAKE3 collision between distinct committed sections anywhere in the family, including sections nobody imports. Applying the guarantees requires ruling out such a collision.

Imports can rename declarations, but [the renaming rules](refinement/theory/Model/Host.lean) fix the three standard axioms and all constants in their types, including `Eq`. [The standard-axiom test](refinement/src/LeapRefinement/Statement/Soundness.lean) requires the exact types. An axiom written with a copy of `Eq` in place of `Eq` fails that test.

When imported data was built on another machine, those provenance requirements extend off the local host. Two cases apply to Leap builds: prebuilt dependency caches (fetched by `leap cache get`, fetched automatically by `leap build` when the dependency set is not complete locally unless `--no-cache` or `--offline` is passed, or reused from earlier downloads in `~/.cache/leap`) and the toolchain libraries and kernel images bundled in a Leap release. A cache archive holds dependency modules' artifacts with their kernel sections and can include the set's dependency snapshot, kernel image, and startup caches. A direct import of a cached kernel section or a load of a cached or bundled image skips local re-checking. Local kernel checks run on the new declarations of modules built from source, converted from stock `.olean` files, or repacked from a cached module for a different set of imports on the local machine (a declaration an import already has can be adopted from that import).

For dependency caches, Leap checks the downloaded archive against a SHA-256 digest from the same server (default `https://leap.mitscha-baude.at/cache/<Lean version>`, overridden by `LEAP_CACHE_URL`) and checks each artifact against its own content hash, taking a module's entry only under the module's own key. Those hash checks do not establish provenance along a matching-build run graph (for a download those builds ran elsewhere and the packager may itself have reused artifacts), so using the cache trusts the cache host to supply genuine, unmodified output of matching kernel runs. Because Leap binaries come from GitHub releases of `zksecurity/leap`, the cache host is a trusted party beyond the release, whereas bundled toolchain libraries and kernel images sit inside the release's own trust boundary (see [shipped libraries and downloads](../../lab/ideas/kernel-soundness/production-applicability.md#shipped-libraries-and-downloads)).

## What to trust and what to check

| Condition | Inspectable evidence | Limit of that evidence |
| --- | --- | --- |
| The executable contains the kernel modeled in Lean | [Extraction recipe](aeneas/REPRODUCE.md), [Generated.stamp](refinement/generated/Kernel/Generated.stamp), [check-image.py](audit/check-image.py), release binary digests | Matching source does not verify `rustc`, Charon, or Aeneas. A digest identifies a file without proving its behavior. |
| Logical foundations and modeled libraries match their specs | [Base assumptions](../../lab/ideas/kernel-soundness/stateful-layer-premises.md) (Lean axioms, inaccessible cardinals, Rust library laws) and [host rules](refinement/src/LeapRefinement/Host/WellBehaved.lean) | These are assumptions about the proof system, OS, and external libraries, not proved properties of them. |
| Clients respect handle ownership and borrowing | [Caller rules](refinement/src/LeapRefinement/Statement/Host.lean), [worker.rs](../../leap/src/kernel/worker.rs), and [checker dispatch tests](../src/parse/checkers.rs) | Every call path must pair exits, honor borrows, and retire unwound inputs. Shared pointer counts alone do not prove reader lifetimes. |
| Imported data comes from its producer and stays intact | [snapshot.rs](../src/snapshot.rs), [checkpoint.rs](../../leap/src/build/checkpoint.rs), and [multi-process host rules](refinement/src/LeapRefinement/Statement/MultiProcessHost.lean) | A rename does not rule out interference with a staging file, mapped bytes must stay stable, and read permission or hash checks do not prove provenance (including for downloaded dependency caches and bundled release images). |
| All paths reaching the kernel are accounted for | [Consumer inventories](consumer-inventory/README.md), [native ABI](../../leap/lean-rt/src/native/abi.rs), [foreign calls](../../leap/lean-rt/src/capi.rs), and worker startup | Direct call lists miss callbacks, loaded native code, and IPC, and a possible target is not necessarily the actual target. Every command, worker, and subprocess needs its own assessment. |

## How to check a particular build

From a Git checkout containing the stamped source revision:

```sh
python3 -I kernel/verification/audit/check-image.py HEAD
```

This verifies the source tree, extraction recipe, generated files, and kernel interface fingerprint against the proof statement.

To check the proof itself, follow the [build and audit instructions](README.md#checking-the-proof-and-audit) and run the axiom walk from `kernel/verification/refinement/` to confirm neither theorem depends on `sorryAx` (Lean can build a theorem that depends on an admitted step):

```sh
lake env lean -DmaxHeartbeats=20000 scripts/end_walk.lean
```

For a distributed executable, start from the release record under `consumer-inventory/releases/<tag>/` once published (`release.json` for source, compiler, and executable digests; `cli.json` and `elaborator-worker.json` for compiled operations) and follow the [inventory verification steps](consumer-inventory/README.md).

A release assessment should pin the exact distribution, inventory, and proof revisions, link each process's entry points, callbacks, lifetimes, and error paths, and mark unresolved paths explicitly. If a matching record or argument is missing, coverage remains unestablished, and auditing the kernel worker alone leaves the client and other processes open.

See the [elaborator caller guide](../../leap/KERNEL-CALLERS.md) for concrete change scenarios and [production applicability](../../lab/ideas/kernel-soundness/production-applicability.md) for the call-boundary and release-coverage conditions.
