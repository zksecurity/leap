# What Leap’s kernel guarantee covers

Leap translates source text into declarations, such as definitions and theorems, and sends them to a separate process, the **kernel worker**, to check. On a successful module commit, the worker returns a sequence of bytes called the **kernel section**. Leap stores this section alongside other data in a compiled module file (a `.leap` artifact).

Leap also checks compiled modules and exports by **replay**. The `leanchecker` and `leap check` commands check declarations in their own process. In default mode `leanchecker` can accept imported theorem statements as axioms. Use `--fresh` to check the proofs in the imports too.

**The guarantee covers only the declarations the kernel accepted.** Lean code can catch the exception raised by a refusal and keep a separately checked replacement, such as an axiom in place of a failed proof.

A zero exit status alone does not establish that every original proof passed or that a theorem uses no axioms. Suppressing a diagnostic about a failed proof is different from catching the exception. A source build can fail even when the module’s message log shows no error.

Two formal theorems cover different scopes. The single-session theorem (`Leap.Statement.kernel_sound`) applies to calls within one checking session. The multi-process build theorem (`Leap.Statement.MultiProcess.kernel_sound`) tracks declarations across separate sessions, module imports, and saved copies of kernel state.

Each imported section or loaded state points back to the operation that produced it, forming a directed acyclic graph (DAG). Both theorems include the same two examples, one in which the kernel accepts a definition and one in which it refuses a definition. Each example uses a single session. The build theorem itself includes no example of one process importing a module from another.

## When the guarantee applies

The [results below](#6-what-each-result-means) depend on the caller and host checks in §§1–3 and the following four conditions. The fourth applies when a run reuses a kernel section or saved state.

1. **Verify zero admitted proof steps.** Both theorems are proved on Lean 4.36.0 with no admitted steps (`sorryAx`). Verify this on the revision under review by running `lake env lean -DmaxHeartbeats=20000 scripts/end_walk.lean` from `kernel/verification/refinement/`. If a change introduces an admitted step, the guarantee becomes conditional until that step is closed.
2. **Accept the trusted base and hash assumption.** You must trust the Rust compiler and the [assumptions about the computer and operating system](stateful-layer-premises.md). For runs using the multi-process theorem, rule out its alternative outcome, `MultiProcess.HasBlake3Collision`. Two distinct kernel sections committed in the runs under consideration must never have the same BLAKE3 hash, even if neither section is imported.
3. **Assume no external tampering.** Outside actors must leave Leap’s files and processes on the machine alone. Leap’s own code must still preserve the bytes it writes and reads.
4. **Trace every import and saved state to a compatible producer (§4).** Every imported kernel section and every load of saved kernel state must match the exact bytes produced by an earlier operation in the same run or another run at the same kernel revision. This includes local files, the libraries shipped with Leap, and downloaded archives reused in later builds. For distributed files, you must trust both their production and their delivery, even on a machine that builds offline.

## 1. Which sources and calls the check covers

Application source paths are relative to `leap/src/` unless noted otherwise. The `Production-source` trailer identifies the source for the call inventory, replay paths and descriptions of worker and editor behavior. The `Production-lines` trailer identifies the source for the numbered references in the worker and build analysis. From the repository root, print both revisions with

```sh
git log -1 --no-merges --grep='^Production-source: ' --format='%(trailers:key=Production-source,key=Production-lines)' -- lab/ideas/kernel-soundness/production-applicability.md
```

For a release, compare each source revision with the release’s `kernel/`, `leap/` and `release/build.sh`. Check the named functions in each mode and renew each verdict in §6 using the release checklist below.

### Is this the kernel represented in the proof?

`kernel/verification/audit/check-image.py` compares the kernel's Rust sources, package description, locked dependencies, and build script against `Generated.stamp`, the record of the translation into Lean.

All 20 packages in `kernel/Cargo.lock` match `leap/Cargo.lock` by version, source, and checksum. Building the full application enables additional dependencies for `cc` (`jobserver` and `libc`), `bytemuck` (`bytemuck_derive`), and `num-bigint` (`serde`). The system-interface library `leap-sys` also uses `rustix` 1.1.6.

### Do the build settings agree?

The release builds `leap-elab` for x86-64 or AArch64 with the `measure` profile, which inherits `panic = "abort"` from `release` (`release/build.sh`, `leap/Cargo.toml`). The kernel’s `diagnostic` feature, debug assertions and overflow checks are off, matching `kernel/verification/aeneas/translate.sh`. At startup, `main.rs` calls `kernel::configure_rules`. It dispatches the decoder child before `stack::run(command)`. The function `command` recognizes the executable name `leanchecker` even when the release installs no command by that name.

### Which code calls the kernel?

Seven files under `leap/src/` call the kernel outside tests.

- `kernel/worker.rs` owns the checking sessions used for builds and editor requests. Its `BuildKernel::Local` variant is test-only. `kernel.rs` translates declarations and queries. `kernel/report.rs` reads names, levels and terms for diagnostics.
- [`build/leanchecker.rs`](../../../leap/src/build/leanchecker.rs) checks exports using the translation in `kernel.rs`. [`build/leanchecker_stream.rs`](../../../leap/src/build/leanchecker_stream.rs) checks streamed modules. Both create their own `Input`. The `leap check` and `lake check` entry points reach these paths through `build/check.rs`.
- `build/cache.rs` uses `snapshot::path`. `build/dependency_cache.rs` calls `snapshot::load_bootstrap_mapped` when validating a dependency image.

### Are the calls modeled?

Across these modes the application uses 43 modeled operations. Of these, 27 belong to the session alphabet `Call` and 16 are additional operations in `MultiProcess.Call`. The streaming checker uses `name_text` for diagnostics. Only tests call `term_counts` and the unmodeled `Input::count`.

Account separately for `snapshot::path`, `is_special_name`, `universe_args`, `UniverseArgs::as_slice` (also through dereferencing), `Error::exception`, `Error::provisional_constants`, and `limits::with_limits`. `kernel::configure_rules` sets the process configuration through `limits::configure` (§3).

The worker’s `select_branch` uses `is_special_name` to decide which hidden declarations to retract immediately. The kernel can look up those names even when the declaration being checked does not mention them. The `display_name` operation belongs to the session trace. It may intern a name for display without installing a declaration.

### Call alphabet and release checklist

`MultiProcess.Call` and `MultiProcess.CallReturn` in `kernel/verification/refinement/src/LeapRefinement/Statement/MultiProcessAPI.lean` extend the session alphabet `Call` in `src/LeapRefinement/Statement/KernelAPI.lean`. A successful `writeBootstrap` event records the bytes published by the rename even though the Rust function returns unit.

| Category | Rust entry point | Return or handle | Used by (under `leap/src/`) |
|---|---|---|---|
| **Session operations** | `Input::new`, builders, `declare`, `flush`, `checkpoint`, `commit_checkpoint`, `rollback`, queries, inspections, memory calls | `CallReturn` | `kernel.rs`, `kernel/report.rs`, `kernel/worker.rs`, `build/leanchecker.rs`, `build/leanchecker_stream.rs` (subsets below) |
| **Root creation** | `Input::new_root(threads)` (`parse.rs`) | `InputId` (`root = true`) | `kernel/worker.rs` |
| **Module identity and visibility** | `name_native_module(module, name)`, `register_unexposed_defs(module, display_names)` (`parse/views.rs`) | `Result<()>` | `kernel/worker.rs`, `build/leanchecker_stream.rs` (default mode) |
| **Root view** | `enter_root_view(module, name, imports, partial_axioms, expose_all, expose_private_of)` (`parse/views.rs`) | `Result<()>` | `kernel/worker.rs` |
| **View naming and inspection (part of `Call`)** | `visible_constant`, `declaration_name`, `declared`, `display_name`, `repeated`, `view_generation` (`parse/views.rs`) | `Name` / `bool` / `u64` | `kernel.rs`, `kernel/worker.rs`, `build/leanchecker.rs`, `build/leanchecker_stream.rs` |
| **Module transactions** | `begin_module_artifact`, `commit_module_artifact`, `rollback_module_artifact` (`artifact/{mod,io}.rs`) | `ModuleCheckpoint` / `Section` / `()` | `kernel/worker.rs`, `build/leanchecker_stream.rs` (default mode) |
| **Section import** | `import_module_artifact` (`artifact/io.rs`) | `Provenance` | `kernel/worker.rs` |
| **Bootstrap snapshots** | `snapshot::write_bootstrap`, `snapshot::load_bootstrap_mapped`, `snapshot::load_bootstrap_mapped_root` (`snapshot.rs`) | `io::Result<()>` / `io::Result<InputId>` | `kernel/worker.rs`, `build/dependency_cache.rs` (`load_bootstrap_mapped` only) |
| **In-process freeze/thaw** | `snapshot::freeze`, `snapshot::thaw` (`snapshot/thaw.rs`) | `Result<Arc<Frozen>, (io::Error, Input)>` / `InputId` | `kernel/worker.rs` |
| **Checking pools** | `checker_pool`, `Checkers::clone`, `Input::bind_checkers` | `PoolId` / `()` | `kernel/worker.rs` |

### Which calls does replay make?

Export replay uses 17 session operations and streaming replay uses 18. They share 15, for a total of 20 distinct session operations.

- Both paths use `Input::new`, `str_name`, `num_name`, `level`, `node`, `declare` and `flush`. They also call `get_decl`, `name_key`, `get_level`, `get_node`, `visible_constant`, `declared`, `declaration_name` and `display_name`.
- Export translation via `ToKernel::name` and `ToKernel::expr` also reaches `repeated` and `view_generation`.
- The streaming path also uses `name_text`, `checkpoint` and `rollback`.

Default replay with module views adds the five module identity, visibility and transaction operations in the table. These calls require `MultiProcess.Call` even within one process. Fresh and export replay use only session calls.

### Release checklist

#### Source and build match

Run `python3 -I kernel/verification/audit/check-image.py HEAD` against the release revision to verify kernel sources, `Cargo.toml`, `Cargo.lock`, build script, extraction inputs, and generated Lean image against `Generated.stamp`. Check the release’s pointer width (`Usize`), features, conditional compilation, overflow and debug settings, and panic behavior against the proof.

#### Call inventory

In `Statement/BuildPremises.lean`, each `ConsumerBuild` records one executable, its `argv[0]` mode and an entry list. Check both lists in `BuildIdentity` (`elaborator.inventory` and `cli.inventory`) for each pairing of modes. The `leanchecker` CLI list must include default replay, `--fresh` and `--from-export`, including indirect calls through `ToKernel`.

Compare the [compiler-derived inventories](../../../kernel/verification/consumer-inventory/README.md) with the seven source files above, including wrappers, imports and callbacks. The CLI roots include `leanchecker`. Check its handoff to `--leanchecker-decode-child` in the elaborator-worker inventory, and trace the check commands through both the `leap` and `lake` roots. Inspect unresolved indirect calls in each mode.

`ConsumerCallsCovered` requires every entry in both lists to belong to `Call`. The complete `leanchecker` list needs `MultiProcess.ConsumerCallsCovered`, which also permits module operations and the stateless `snapshot::path` helper. `ReleaseAudit.Coverage` and `ReleaseAudit.DagCoverage` check membership for supplied lists. Neither establishes completeness. Check the helpers above and cancellation polls separately. The standalone `leap-kernel` reader `read_and_check` lies outside both alphabets.

#### Safe-caller and execution rules

Safe Rust enforces the borrow, exclusive-access, and move rules (`CallerBorrowing`, `MultiProcess.CallerBorrowing`), synchronous calls pair returns with invocations (`CallReturnPairing`, `MultiProcess.CallReturnPairing`), and `panic = "abort"` ends the process on panic so no input is reused after an unwind (`NoReuseAfterUnwind`, `MultiProcess.NoReuseAfterUnwind`).

Verify that unsafe code, foreign calls, native callbacks, and forked workers preserve live resources, avoid overlapping calls on a single lane, and leave inherited kernel handles untouched.

#### Host effects and pool handles

Verify that checking-pool clones, binds, thread entry, and drops match the host rules (`src/LeapRefinement/Host/WellBehaved.lean` and `src/LeapRefinement/Statement/MultiProcessHost.lean`), and that mapped backing files stay byte-stable through the last read by every user.

#### Producer linkage (multi-process theorem)

Establish `ArtifactProvenance`: every successful import matches an earlier successful module commit with the exact same bytes and BLAKE3 hash (`importMatch`), every successful bootstrap load matches an earlier successful bootstrap write of the exact same bytes (`snapshotMatch`), and event order plus producer edges admit a strict ranking.

Verify `MultiProcess.ExternalStagingUnmodified` for writes relied on by loads (no other writer modifies a staged file before rename), trace pre-existing local, cached, and downloaded files to their producers, and retain the theorem’s `MultiProcess.HasBlake3Collision` alternative.

## 2. Code outside Rust’s automatic memory checks

Both the kernel and the application forbid `unsafe` Rust in their crate manifests. The `leap-elab` executable uses `mimalloc`. The worker relies on `leap-sys` for operating-system and runtime calls. Below, `worker.rs` means `leap/src/kernel/worker.rs` unless noted otherwise.

### Lean runtime

Although the binary links Lean’s runtime, the worker enters at `leap/src/main.rs:64` and decodes requests into an empty store. It never opens the application’s memory-mapped modules, calls native Lean code, or runs Lean callbacks. The shared storage functions in `env.rs:663–723` are used only by the process building multiple modules.

### Reading untrusted module files

For compiled modules, `spawn_decoder_child` starts the same executable again as a child process with `--leanchecker-decode-child`. The child decodes Lean’s `.olean` files or Leap’s module and constants data. The parent reads framed values from a pipe with `WireReader` and constructs kernel handles locally. Process separation alone does not establish that the frames faithfully represent the input files. Check the parent’s validation and the host assumptions for the entire replay. The child applies filesystem and network restrictions only when the request supplies `sandbox_ro_paths`.

For `--from-export`, `parse_export_reader` parses line-delimited JSON in the checking process. Its translation and the parent’s stream handling both lie outside the kernel proof.

### Memory allocation and process control

The worker configures allocator options, releases memory, and writes profiling data before exiting. It sets process restrictions and asks Linux to terminate it if a specified parent exits. None of these calls receives a reference to kernel data (`main.rs:58`, `worker.rs:4513–4547`, `leap/leap-sys/src/{allocator,process}.rs`, `leap/leap-sys/src/{allocator,profile}.c`).

### Reading large files

Memory mapping lets the worker read a **saved image** (a file holding the kernel state after checking several modules) straight from disk. `map_immutable` opens a read-only mapping (`artifact.rs:354`, `worker.rs:4469`), and `release_mmap_pages` lets the operating system discard clean pages and read them back later.

The backing file must retain the same bytes through the last read by every user, including users of a shared mapping (§4). Recovery truncates only status and trace logs (`build/recovery.rs:234–256`).

### Measurement and scheduling

`leap/leap-sys/src/perf.rs` reads performance counters into local variables, and `yield_to_zygote` lowers the session thread’s scheduling priority (`build/recovery.rs:522`, `worker.rs:3486`, `leap/leap-sys/src/uv.rs`). Neither accesses kernel data.

## 3. Who owns each checking session

The formal proof specifies permitted executions as `Runs` (session calls) and `MultiProcess.Runs` (including module operations).

**Direct replay.** One caller thread owns each fresh `Input` and makes synchronous calls with shared or exclusive borrows. Parallel shards have separate inputs and decoder children. The inputs use the default checking pool (`Checkers::Process`). Replay does not bind a pool or install a `with_limits` scope. The release aborts on panic.

Export replay (`replay_consts`) and streaming replay flush before comparing generated declarations. For duplicate theorem proofs, `verify_post_checks` saves a checkpoint, submits the proofs under temporary names, flushes on successful submission and rolls back. The temporary declarations are covered at the successful flush. They do not survive rollback. A failed check or rollback fails replay.

### Kernel worker sessions

**Calls and replies.** The main connection and each additional session run on their own threads. Each thread owns its kernel state and processes requests in sequence, so every call returns to the thread that made it. Rust enforces exclusive access during changes, and any panic stops the process. The listener threads that accept new sessions and cancellation signals never touch a session’s kernel state (`worker.rs:2575,3187,3280,3535–3554`).

**Background checks.** Each worker slot holds a pool handle. Session slots share a pool unless instruction counting is enabled. Other slots have their own pools (`slot_checkers` in `kernel/worker.rs`). The worker binds a clone of the slot’s handle to each input it uses for checking. An idle checking thread may retain its own handle even after an input is discarded. Each thread runs one task at a time and sends the result back on that task’s reply channel (`kernel/src/parse/checkers.rs:25–50,116–159`).

**Cancellation.** Each connection’s request thread stores its connection in thread-local storage so `with_limits` reads the right cancellation flag for each batch. The worker clears the flag before reuse, and the cancellation listener sets it for the targeted connection. The kernel notices cancellation when it checks that flag (`worker.rs:3179,3209,3260,3680,3995,4034,4217`, `kernel/src/limits.rs:129–131`).

**Creating and ending sessions.** When a build forks a lane or the editor forks a worker from its template, the child closes its copies of the inherited worker descriptors without flushing buffered requests. It takes over a separate session that the parent connected before the fork (`close_inherited_in_fork` and `BuildKernel::from_stream` in `kernel/worker.rs`, called from `build/driver.rs` and `build/lsp_env.rs`).

On retirement, the main worker drops its kernel before waiting for active sessions to finish. No session can retire the main worker. On a quit request or a closed connection, the main worker exits without running the kernel’s destructor (`worker.rs:2703–2724,3557`).

**Sharing state.** The worker can freeze a checked kernel state so multiple sessions can start from it, each receiving its own working input. The sharing test counts references to the cache of decoded pages independently of the underlying file (`kernel/src/storage/page_cache.rs:72–88`).

A background image writer receives its own input from the frozen state and counts as active until it finishes. Its helper thread only releases clean pages and exits before the writer finishes (`worker.rs:3223–3245,3397–3470`).

**Numeral size limit.** The process reads `LEAN_NAT_MAX_SIZE` once into a process-wide `OnceLock` via `limits::configure` (called explicitly by the host or on first initialization of the `DECLARING` thread-local limits while `Rules` is empty), and `kernel-worker` inherits the variable from its parent process environment (`kernel/src/limits.rs:11–95`). Parsing follows stock Lean 4.36's base-10 `strtoull` end-check rules: an unset or malformed value gives 128 MiB, `0` sets a zero-byte ceiling, a representable negative value wraps modulo `2^64`, and overflow saturates to `u64::MAX`. Each checking entry reads `Limits::declaring()` once and threads its `Config`, `with_limits` preserves the config (`kernel/src/limits.rs:103–116`), and the two isolated checks (`builtins::validate`, `kernel/src/builtins.rs:127–135`, and native schema verification in `Engine::without_native`, `kernel/src/nbe.rs:1939–1951`) stay fixed at `Config::DEFAULT` (128 MiB). The proof allows an arbitrary `Config` at each read of the limits, including reads by different jobs and processes. Like Lake, Leap leaves `LEAN_NAT_MAX_SIZE` out of its build cache keys. Raising the ceiling can let the kernel or worker run out of memory.

## 4. Where the bytes came from

Leap can import a module’s kernel section or load a saved **image** of checked modules. In the proof, `ArtifactProvenance` records the links back to contributing operations. Every successful import requires an earlier successful commit, in the same run or another run, with the exact same bytes and hash (`importMatch`).

Every successful image load requires an earlier successful image write, in the same run or another run, with the exact same bytes (`snapshotMatch`). Follow these links through the contributing operations in the same run or in earlier runs at the same kernel revision, including the modules used to build each image. The hash-collision alternative applies only once these links are established.

### Files replayed by the checker

Replay constructs declarations from the input files. It imports no kernel section and loads no bootstrap image. This includes core declarations read from Leap’s shipped artifacts. The kernel theorem needs no earlier producer for those files.

Default replay can use a flat input or module views. With views, `replay_views_isolated_from` names modules and obtains dependency hashes from earlier commits in this run. It opens each module, submits declarations, flushes and checks the generated declarations. It rolls back a final target with no dependents. For other modules it commits a section. Where a later module imports it with definitions hidden, the checker registers those definitions after the commit. The sections stay within the run. The multi-process theorem’s collision alternative still applies to these commits.

### A module built from source

`build/driver.rs:3962–3969,4022–4044` writes the kernel section returned by `commit_module`. If a file already exists under its content hash, the bytes actually read from that file still need a matching producer (`artifact.rs:282`).

### A module converted from Lean’s own compiled file (`.olean`)

Leap can use a converted `.olean` file in place of a local build, calling it a **stand-in**. It opens a module, strictly checks every new declaration without replacements, and commits the module (`build/driver.rs:3592–3646`, `worker.rs:707–768,3888–3894`). Any declaration already available from an import can be reused under the adoption rules below.

### A cached module packaged for a different set of imports

Leap checks the new declarations and commits a fresh kernel section. Both the sequential and parallel paths store the returned bytes. The parallel path skips the check request when all declarations are already available or the list is empty (`build/checkpoint.rs:495–536,1983–2006,2084–2104,3822–3904`, `worker.rs:657–690,1839–1855`). Pre-existing files require the same producer check as source builds.

### Images saved during a build

Trace every module used to build the image, including any prefix loaded from a prior image. The worker calls `write_bootstrap` for both intermediate and final images (`build/driver.rs:2036,2083`, `worker.rs:3437–3439,3953,4306–4334`). Every later copy must preserve those bytes.

### Local files and reused mappings

Account for the user cache, workspace files, imports from before a build starts, and any store the worker has permission to read. For a root image reused from `ROOT_IMAGE_CACHE`, trace the file already mapped in memory (`worker.rs:4447–4452`). Paths, build identifiers, permission records, and matching hashes alone cannot establish producer history. Unused files need no producer.

### Shipped libraries and downloads

`release/build.sh:60` copies the toolchain’s prebuilt libraries into the release, and `release/build.sh:94` (`bundle-programs`) pre-builds and bundles toolchain startup snapshots (`kernel.image` under `programs/snapshots/`, built by the release’s `leap-elab` over `root/toolchain` via `bundle_toolchain_startup_snapshots` in `cli.rs`).

`build/dependency_cache.rs:17–24,84–95` downloads libraries from the configured server (`LEAP_CACHE_URL`) and checks each archive against a SHA-256 digest from that same server. Because Leap can import these sections and load these bundled startup snapshots without re-checking their declarations, the release builder or server must supply the output of compatible kernel runs, unchanged in transit. This applies equally to later builds that reuse an earlier download.

**Reusing a declaration.** For a stand-in, `check_stand_in_adoption` compares an incoming declaration with an existing copy already installed from an import. It checks the signature, declaration kind, and permitted visibility, and compares bodies where required, including theorem proofs on replay.

An imported theorem can also supply a requested axiom without exposing its proof. Because Leap stores the already-installed declaration, the earlier check of that declaration carries the guarantee (`meta/visible.rs:335–440`, `build/driver.rs:3552–3563,3633`, `build/checkpoint.rs:438–451,5925`).

**Reusing a cached section.** After a private edit, Leap can select an earlier artifact as the basis for restoring kernel state. It checks the public, meta, and kernel interface digests, the direct imports and their flags, and the dependency hashes in the manifest.

These checks let downstream modules keep using the earlier artifact. Trace the bytes of the section Leap actually selects to their producer, even when both versions expose the same interface (`build/checkpoint.rs:336–347,2298–2310,4748–4755,4858–4881`, `build/interface.rs:1051,1095`).

**Completing an import.** For a synchronous import, the client waits for a successful worker reply before recording the section as installed. If a replacement worker is taking over, the original worker forwards the module index and hash of a successful user-cache import to it before replying (`worker.rs:1123–1132,1167–1176,3760–3787`).

For packed images, the client maps module indices to the image it uses. It can send several imports before receiving their replies. Before queuing another import, `settle_before_pipelined` in `kernel/worker.rs` waits for any outstanding retraction, bootstrap load, module opening or declaration checks and handles recorded failures. Ordinary imports can overlap other imports. The client checks the pending replies at synchronization points.

If a live worker refuses a synchronous import from the user cache, the build can roll back and rebuild from source (`build/checkpoint.rs:587–614`).

**Publishing an image.** The proof requires that no other writer modify a staged file before it is published (`MultiProcess.ExternalStagingUnmodified`). The kernel serializes writes within a process, creates a fresh temporary file, and renames it into place (`kernel/src/snapshot.rs:49–90,119–140`).

Background writers use distinct numbered destinations (`build/checkpoint.rs:2913,3182,3319`). A cache writer holds exclusive access while publishing a directory and can write an image directly, link an existing file, or copy its bytes into that directory (`build/cache.rs:203–219`, `build/checkpoint.rs:3441–3455,4504–4513,5098–5110`). Replacing a directory entry leaves an already-mapped file intact.

## 5. Local process isolation

The worker receives session connections over private Unix socket pairs. It reads cancellation requests from an inherited pipe and matches each request to a session slot and serial number. It keeps the file recording module-reuse permissions in a private directory and refuses to follow symbolic links when opening it (`worker.rs:2834–2864`). These checks are separate from the theorem. The assumption against outside interference still applies.

## 6. What each result means

The kernel theorems cover accepted declarations in the calls described above, subject to the stated conditions. For runs that load saved kernel state, include the producer history in §4. The descriptions of publication, diagnostics and exit status below come from the application source. The theorems do not prove that behavior.

| Use | Which declarations are covered and how to interpret the result |
|---|---|
| Kernel worker | A checking reply covers the declarations the kernel actually accepted. A successful module commit returns the hash and bytes of that module’s kernel section. |
| Build (`leap build` or `lake build`) | For a published module, trace its kernel section to the successful commit. A failed source build publishes no artifact from that attempt. An import-only root can defer its commit after an edit. Checking for name clashes during elaboration alone does not establish that the kernel accepted those imports together. On success, check which declarations the module retained. Lean code can catch an exception or capture a diagnostic. The kernel checks any replacement separately. |
| Command line (`leap`, `leap exe`, `--run-main`) | Checking and building carry the same guarantee as a build. Running a checked program gives no guarantee about its runtime behavior. The standalone `leap-kernel` reader for line-delimited JSON (`read_and_check` in `kernel/src/main.rs`) is outside the claim. |
| Language server | For a completed document version, the guarantee applies to retained declarations the kernel accepted. The editor can group or suppress diagnostics. The server publishes no compiled module. |
| Default `leanchecker` | Each successful flush covers the accepted declarations at that point, including a final target before rollback. The checker can omit imported proofs and accept their statements as axioms. Soundness then holds relative to those axioms. For a given input, the consistency theorem applies only at prefixes where every accepted safe axiom is one of the three standard axioms at their standard statements. |
| `leanchecker --fresh`, `leap check` and `lake check` | Fresh replay includes proofs from transitive imports. The check commands can reject an axiom before completing kernel replay. Only declarations actually accepted are covered. |
| Replay with `--from-export` | The typed calls used to check the export are covered, independently of the standalone `leap-kernel` reader. |

**Scope of replay.** The kernel theorems do not establish faithful decoding or translation, the correctness of comparisons with generated constructors and recursors, the completeness of an axiom report, agreement with stock Lean or the meaning of the exit status.

**Worker replies.** The worker tries each permitted replacement in a separate check and keeps it only on success. Each refusal records either the accepted replacement or its absence. Strict checking allows no substitutions, and a rejected commit rolls back the module (`worker.rs:3882–3894,4135–4154,4200–4216,4270–4282`).

**Submitting a build.** Leap queues new declarations for checking. When asked to forget a declaration, `forget_consts` in `core.rs` first tries to retract tentative declarations and handles adoptions separately. It reports an error if a declaration outside the pending queue still stands in the kernel after those steps.

At the end of a module, Leap submits the module’s own constants (filtering out adopted imported realizations via `is_own_const`), waits for the worker, and processes any outstanding refusals before writing the module. The worker skips entries it has already confirmed or refused (`build/driver.rs:2601–2619,2634–2636,2658–2716,2782–2794`, `worker.rs:2394–2400`).

**Batch checks.** The build and editor use `filter_realized_kernel_refusals` in `elab/log.rs` to report only the first refusal from each outermost `realizeConst` group. The build’s batch reporter counts each remaining refusal as an error before deciding whether to display a diagnostic. It omits a rejected group from the module’s constants. For an individual declaration it installs the checked replacement or removes the entry. A reporting error or a nonempty list of batch errors fails the source build before publication.

**Checks within a command.** Lean code running another command can receive a refusal before the batch reporter sees it. With `Elab.async false`, a refused `addDecl` can throw an exception that the caller can catch. With asynchronous checking, a snapshot task can carry the error. After waiting for snapshot tasks, Leap uses markers to detect discarded refusals (`build/driver.rs`, `elab/lean_meta/messages.rs`).

The caller can set `suppressElabErrors`. If reporting a refusal adds no error to the command’s own log, `log_kernel_refusals_in_command_with_prior` saves the reason separately, except in an `example` that already had an error of its own. A suppressed diagnostic can therefore still fail the build.

**Suppression and recovery.** The [build tests](../../../leap/tests/checkpoints/runtime.rs) cover both a [synthetic `sorry`](../../../leap/tests/fixtures/suppressed_kernel_refusal_fails_build.lean) and a caller that sets `suppressElabErrors`. With asynchronous and synchronous checking, the module’s messages show no error, yet the build fails and leaves neither an output artifact nor a user-cache entry. In the `suppressElabErrors` example, stock Lean writes a module containing the replacement axiom. Leap blocks the importer, an intentional difference from stock Lean.

**Capturing a logged error.** The [capture test](../../../leap/tests/checkpoints/runtime.rs#L718) distinguishes five cases. With asynchronous checking, `#drop_bad` restores only the saved messages. A snapshot task still reports the kernel error. The build fails and publishes neither module.

The other four cases succeed. Synchronous `#drop_bad` restores the message log. Asynchronous `#drop_bad_captured` waits for the new tasks and restores both the log and `snapshotTasks`. The two `#guard_msgs` cases capture the expected error with either checking mode. In all four, the importer’s `#print axioms suppressedRefusal` lists `suppressedRefusal` itself. The kernel accepted the replacement axiom.

In the [caught exception test](../../../leap/tests/checkpoints/environment.rs), [Lean code](../../../leap/tests/fixtures/caught_kernel_refusal.lean) handles the exception and the module builds. The [importer](../../../leap/tests/fixtures/caught_kernel_refusal_use.lean) uses `#print axioms` to distinguish the results. The replacement for `kernelProbeBad` names itself as an axiom. The proof accepted on retry for `flippedRetried` uses no axioms.

**A failed source build.** Only a successful source build records its output in the source cache. Without a reference build, Leap discards a failed module and blocks its importers. With a reference build, when the driver permits substitution, it rolls back the transaction and tries to install a stand-in.

If that succeeds, the stand-in becomes available to importers, while the original failure stays in the build report and causes a nonzero exit (`build/driver.rs:1246–1309,1338`, `cli.rs:3737–3742,3802,5724–5753,5773–5775,5801,5826–5831,5993–6016`).

**Running a target.** The command line runs the same checks. `--run-main` can execute a target that passed checking even when it differs from the reference build. It runs before any stand-in replaces that target and skips failed targets (`build/driver.rs:1267–1271,3931–3935,4153`, `cli.rs:7622–7641,7719`).

**Editor diagnostics.** The language server can overlap elaboration with checks for several commands. `CommandQueue` in `build/completion.rs` completes them in order. The server drains pending checks at barriers, including before commands that cannot overlap earlier checks, and at end of input. The same realization-group filter and command-level reporting rules described above affect which diagnostics appear. Wait for the requested version to finish, for example with `textDocument/waitForDiagnostics`.

**Edits and cancellation.** To reuse the unchanged prefix after an edit, the server tries to roll back to its saved kernel checkpoint. If the checkpoint is unavailable or the worker cannot reuse it, `resubmit_retained_prefix` in `build/lsp_env.rs` submits the retained declarations again and checks the new refusal list. A refusal invalidates the prefix and causes rollback to the beginning of the file.

Cancellation can cut the saved state back to before the earliest pending kernel check or import lint. The interrupted version is unfinished. Libraries loaded from the build directory still require the producer history in §4.
