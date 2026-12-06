# NDJSON Entry Soundness (M5)

`Input::read` (`parse.rs:488-492`, `read_inner` `515-603`) checks a `lean4export` NDJSON stream into an input. M5 proves that a successful `read` takes an input coupled to a checked world to an input coupled to a later checked world by a declaration stream that admits every installed row with its typing, so that the M1 headlines (`m1_entry_stream_sound`, `…_classical_model_exists`, `…_consistent` in `Layered/Check/EntryPointsSoundness.lean`) hold for traces mixing typed-API calls and NDJSON reads. Line references are to the extraction (`generated/Kernel/Funs.lean`, Rust at `9f5a5d8b4d`). The per-record rewind of `commit_inner` is stated for the re-pinned Rust (below). The re-pin also adds `ensure_reads`, changes `quotient::declare` and replaces `replace` with `env.put`; the steps below follow whichever pin the proof is built on.

## The entry

`read` refuses on a failed transaction, runs `read_inner` and passes its result to `transaction_result`, which sets `transaction_failed` on an error. `read_inner` reserves capacity, sets `defer_submit` and `recording_deps` (`parse.rs:526-527`), runs `ingest::lines` over the stream with a closure whose state is `(lines, Input, Document)` (`Types.lean:3552`), rejects an empty stream (`"missing metadata"`), releases the ingest scratch tables, and flushes. The closure (`parse.rs:528-548`, `Funs.lean:104058`) handles line `n` of the stream:

1. For `n > 1`, `fast_line` (`parse.rs:649-744`, `Funs.lean:102779`) commits an application, binder, constant or name line of the common layouts directly: index-map lookups and `Terms::import_compound` (`term.rs:197-207`) or `import_node` (`term.rs:187-193`). A name line may set `views.read_copy_component`.
2. Otherwise, for `n > 1` and no mutual block in progress, `fast_declaration` (`parse.rs:1562-1614`) reads a theorem or safe definition of the common layout, and the closure calls `declaration` (`parse.rs:1179-1181`) on it, without a checkpoint.
3. Otherwise `general_line` (`parse.rs:606-619`) decodes the line. Line 1 goes to `metadata` (`parse.rs:148-168`), which only validates. Every other line goes to `commit` (`parse.rs:620-624`): `transaction_ready`, `commit_inner`, `transaction_result`. `commit_inner` (`parse.rs:625-632`) commits name, universe and expression records through `commit_term` (`name_record`, `level_record`, `expr_record`, `parse.rs:928-1018`), and for any other record takes a checkpoint, runs `record` (`parse.rs:1021-1053`) and rewinds.

`record` checks that the value is a one-key object and that no mutual block is interrupted, then dispatches:

- `inductive` to `inductive::add` (`inductive.rs:474-482`) and `finish_package`;
- `quot` to `quotient::add` (`quotient.rs:9-15`) and `finish_package`;
- `axiom`, `def`, `opaque`, `thm` to `constant` (`parse.rs:1065-1131`). It builds the declaration with `base_decl` (`parse.rs:464-484`) and installs it with `declaration`. An unsafe or partial definition with a multi-member `all` list, or any definition while a block is open, goes to `clique_member`, which declares the block with `mutual_definition_block` (`declaration.rs:296`) when its last member arrives. A block still open at the end of the stream is rejected.

With `defer_submit`, `install` queues ordinary declarations as jobs and checks them only at the final `flush`. Inductive and quotient records are admitted during the stream, against declarations that may still be queued (`parse.rs:1034-1040`). With `recording_deps`, `install` checks at install time that every constant a queued declaration mentions is already declared, and records which job owns each node and the edges between jobs (`check_dependencies_for`, `parse.rs:1223-1236`, `1651-1672`, `1723-1825`).

## Headline

`EntryTrace` is `M1EntryTrace` with one more step, `read`. Its Rust transition is `read inst inp input size = Result.ok (.Ok (), inp')`, and it carries a `DeclStream S₀ S₁` and the coupling `M1InputCoupled` at both ends. `entry_stream_sound` is the M1 soundness headline for `EntryTrace`, proved by the same compilation to `DeclStream`.

The step builder is `read_sound`: given the shell laws and the line law below, an input coupled to `S₀` with `WorldAgreesC` and with the tables between entry points (`EntryPhys`: live ingest index maps, dependency recording off with an empty owner table, a closed dependency table and no open mutual block), a successful `read` gives `S₁`, a `DeclStream S₀ S₁` whose steps admit every safe installed row in stream order with its typing, `M1InputCoupled inp' S₁`, `WorldAgreesC` at `S₁`, and `EntryPhys inp'`. `Input::new` starts with `EntryPhys` and every entry point keeps it, so `EntryTrace` carries no premise on these tables.

Unsafe and partial constants, mutual definition cliques (which Lean only admits unsafe or partial) and unsafe inductive blocks are installed without a logical step: their step is physical only and keeps the logical world. Nested blocks (`nnested > 0`) are admitted by `generate_nested`; the existing admission (`InductiveEndToEnd`) is for `nnested = 0`, and `CheckBlockNested` covers a nonempty nesting only at zero parameters, so nested blocks beyond that are an explicit scope condition of `read_sound` until their admission is proved.

The stream may declare any well-typed axiom, including one that refutes classical logic (`axiom bad : ∀ P : Prop, P`). Admission does not need a model. `entry_stream_classical_model_exists` and `entry_stream_consistent` are corollaries under the hypothesis that every step of the stream is `StepOK Entry.SetSupported`. For a step admitting an axiom, that is `ClassicalAxiomOK` of its type, a premise on the stream and not a check of the kernel.

`read_and_check` (`drop_ingest = true`) consumes the input and drops the environment's name interning (`env.rs:648-650`) before the final flush (`parse.rs:599-602`), which breaks the intern-inverse clause of `NameTablesOK`, so its settlement cannot use that clause. It gets a terminal theorem: the `DeclStream` and coupling at the flush, with no invariant on the consumed input.

## The line law

`ingest::lines` is external in the extraction (`FunsExternal.lean:1006-1022`). Its contract joins the shell laws of `InHouseShellOps` (`EndStatement/Statement.lean:998`):

`ingestLinesLaw`: if `ingest.linesT0read_innerclosure inst inst input s₀ = Result.ok (.Ok (), c, c₁, c₂)`, there are states `s₀, …, s_k` and slices `ℓ₁, …, ℓ_k` such that each `call_mut s_{j-1} (j, ℓ_j)` returns `(.Ok len_j, s_j, …)`, the line numbers are `1, …, k`, and `c.1 = s_k.1`, `c₁.2.1 = s_k.2.1`, `c₂.2.2 = s_k.2.2`.

This is what `ingest.rs:363-397` does on success: it calls `consume` on consecutive lines numbered from 1 and stops at the first error. The law says nothing about which bytes the lines hold, and the proof needs nothing about them. An error from the stream is out of scope: `read` then only sets `transaction_failed` (below).

## Two passes

A logical step per line is not available during the fold: a queued declaration is not yet checked, so no `WorldAgreesC` holds for it until the final flush. `read_sound` therefore has two passes.

**Physical fold.** Over the closure states, an invariant `ReadInv` holds: the M1 invariants (`StoreOK`, `LevelArenaWF`, `InstOK`, `EnvOK`, `NameTablesOK`, `StoreInvAt`, `PinD2At`), `IngestTablesOK`, the views' state (`views.read_copy_component`, `views.local`), the dependency tables, and the pending facts of the installed rows. The pending facts are conditional per-record facts:

- a queued row has the typing obligation its job discharges when checked;
- a package row admitted during the stream has its typing given that every queued row it depends on is checked;
- the install-time dependency check gives the footprint property over `CFootprint`: every constant a row mentions, through fixed spellings and transitively through the rows it reaches, is declared earlier in the stream or in the same atomic block. This rules out cycles such as `thm f := g; thm g := f`. It covers both modes of the check (`check_dependencies` and `check_dependencies_for`) and needs the dependency tables (`dependencies`, `dep_graph.owner`) not to be stale for any node they mark.
- a queued job keeps only handles made before the record that queued it: its type and value come from the index maps, filled before the checkpoint, and `job.value` aliases the row's body.

**Assembly.** After the final `flush` settles every queued job (`flush_ok`, `finish_batch_metalean_sound`), the conditional facts all hold. The `DeclStream` is assembled in stream order: by the footprint property, each row's logical step needs only rows before it.

## The ingest-table invariant

`base_decl` takes its handles from the index maps, where the typed path validates them in `into_decl` (`declaration.rs:167-190`). `IngestTablesOK inp` says that every value of `inp.names` is a name handle of `inp.env`, every value of `inp.levels` a level handle of `inp.t.u.levels`, and every value of `inp.exprs` a node handle of `inp.t.scope.nodes` that decodes to a term without free variables. The builders keep it by inserting the handle they just made. Declarations, packages and flushes keep it because they only extend the arenas and the name table. The rewind keeps it because the maps only change in `commit_term`, before the checkpoint. `visible_constant` maps a name handle to a name handle.

## Steps

**Builders.** `name_record` is `env.str_name` or `env.num_name` plus a map insert, as `str_name` and `num_name` are; a string part may set `views.read_copy_component`. `level_record` is `t.succ` or `t.level`, as `level` is. `expr_record` and `fast_line` build nodes with `import_node`, which is `Storage.node` with sharing only for leaves (`scope_backend.rs:485-495`), and `import_compound`, which appends a compound node with `Meta.combine` of its children's metadata and no local (`scope_backend.rs:468-473`). When the children have no free variables, that is the metadata `Storage.meta_of` computes, so `import_compound` stores what `Storage.node` without sharing does. `MData` only aliases an index. Builders write no rows.

**Declarations.** `constant`, and `fast_declaration` followed by `declaration`, call `install` (`parse.rs:1187-1280`) as the typed path does, with `base_decl` in place of `into_decl`. `IngestTablesOK` gives what `into_decl`'s handle checks give, and `base_decl` rejects duplicate universe parameters as `into_decl` does. `fast_declaration` presets a theorem's `identity`, which `install` otherwise fills in; identities serve only redeclaration checks. These steps use the install-level lemmas under the typed `declare` builders, generic in the theorem and fingerprint flags.

**Mutual definitions.** `clique_member` collects records into the input's `clique` and calls the typed path's `mutual_definition_block` on the complete block. Until then the record only changes `clique`. `record` refuses any non-`def` record while `clique` is set, and an open clique fails the stream.

**Quotients.** `quotient::add` is `base_decl` with `Kind::Quot` followed by `quotient::declare`, the typed path's function. `quotient_declare_sound`, `quotient_declare_metalean_sound` and `finish_package_ok` apply unchanged.

**Inductive blocks.** `inductive::add` reads types, constructors and recursors with `base_decl` and `uint`/`flag`/`constant_names` in place of `into_decl` and typed fields (`inductive.rs:639-720`, `837-880`), then runs `block_header`, `ordered_ctors` and `check_block` with `BlockRecords::Export(recs)`. The existing proofs of `check_block` (`CheckBlock`, `CheckBlockNested`, `InductiveEndToEnd`) take `BlockRecords::Generated`, safe blocks and no nesting. M5 generalizes them over `BlockRecords`, for safe blocks with and without nesting. The Export differences are:

- *Supplied metadata*: the type records carry `numNested`, `isRec` and `isReflexive`. `generate_nested` checks the nested count against the computed one (`inductive.rs:2893-2902`), and `check_block` checks the flags (`inductive.rs:588-600`). These are pure checks. The record counts are `usize` where the typed path's are `u32`, so the bound `CheckBlock.lean:712` takes on the metadata is a premise the Export path establishes. `declare_inductives` (`inductive.rs:2973-3001`) installs the supplied per-type flags on restored nested blocks (`inductive.rs:1217-1230`).
- *String literals*: `check_block_literals` reads the supplied recursors' rules too and may set `string_package` (`inductive.rs:609-618`, `626-635`).
- *Reserved names*: `reserve_names` also reserves the supplied recursors' names, and the generated recursors are not added to the names `validate_all` (`inductive.rs:820-834`) revisits. In their place it validates the supplied recursors, installed by then.
- *Supplied recursors* (`verify_recs`, `inductive.rs:1878-1900`): each supplied recursor names a generated one. Its metadata equals the generated recursor's and its universe parameter count matches. Its type and rule right-hand sides, instantiated at the generated parameter levels (`param_levels` of the generated names), are `same_term` (`inductive.rs:120-145`) to the generated ones. When the parameter lists differ, `params_within` restricts the supplied terms to their own parameters. `declare_supplied` installs the supplied row with the generated recursor's `induct`. Instantiation normalizes levels (`substitute` through `make_max`/`make_imax`, `verified_level_subst.rs:99-105`), so the installed term may differ from the generated one syntactically (`Sort (max 0 v)` against `Sort u`) and agrees with it only up to level denotation. The installed row's reading is therefore derived by conversion: `instantiate_levels_ok` (`Instantiate.lean:806-813`) reads the instantiated term as the installed term's reading with the parameters substituted, `same_term` gives the generated term's reading, and universe parameters are positional in `Metalean`. Together these read the installed row as the generated recursor. The transport runs backward, from the generated handle to the supplied one, for the type and for every right-hand side zipped with its generated rule: `ExprDenotes` and `ExprProjTeleOK` of the supplied handle under its own parameters follow from those of the generated handle under the generated parameters, through `instantiate_levels_ok` with the positional renaming. `UnivDenotes` reads into `Metalean`'s level quotient by evaluation, so a level and its instantiation read alike under the positional renaming (`LvlDenotes.inst`, `LvlDenotes.unique`). The supplied and generated parameter lists differ in names but have the same length, and the transport states the generated reading as the supplied one instantiated at the renaming `i ↦ param i`, which needs no cast between `Expr ζ ps.length n` of the two lists. The transport proves that the two readings agree, not that the supplied side has one: a level such as `imax q 0` with `q` outside the parameters normalizes away under substitution. The supplied term's positional level readings come from `verify_rec`'s branch (`inductive.rs:1953-1959`); `declare_supplied` installs the row through `replace` (`inductive.rs:1915-1930`) and runs no universe-scope check of its own. When the parameter lists are equal, instantiation at the generated parameters is the identity (`instantiate_levels_identity`), so `same_term` makes the supplied terms the generated ones and their readings are the generated readings. When they differ, `params_within` accepts the supplied type and every rule right-hand side, and its soundness (`params_within_levelsOK`) reads every level of each over the supplied parameters, which `base_decl` makes distinct (`parse.rs:465-468`). `SuppliedRecCert` exports this disjunction.
- *Omitted recursors*: generated recursors the stream leaves out are removed from the declaration map (`verify_recs_loop1_journaled` frames this). `reject_omitted_reductions` ensures no supplied rule mentions them, which keeps installed terms closed over declared constants. Their names stay reserved (`Environment::recursor_family`, `env.rs:575-578`; `inductive.rs:3451-3462` tests this), so no later row takes them. The logical step adds the full block. The physical correspondence is partial: it relates exactly the installed rows to their block entries, and the omitted recursors are not resolved in `WorldAgreesC`.

**Commit and rewind.** The pinned `commit_inner` rewinds both arenas after a record. `install_inductive_metadata` (`inductive.rs:2937-2971`) stores the block's `result` and `index` levels, which may be interned during the record (Prelude's `HEq`, with index sorts `u+1` and `u`, interns a fresh `max`). The rewind then cuts them. The re-pinned Rust keeps the levels: `commit_inner` rewinds only the nodes (`rewind_nodes`) and asserts that no row the record wrote names a discarded node (`check_kept_handles`). M5 proves `commit_inner` for the re-pinned form (`CommitRewind.lean`). The record only extends the node arena, so the rewound arena holds exactly the checkpoint's nodes and every reading at the checkpoint holds again; the store invariants of the rewound terms come from the checkpoint's decodings and the record's metadata. The assertion's success bounds every remaining written row's type, value and rule right-hand sides by the checkpoint. The dependency tables are not rewound, so they stay closed only if the record marked no node at or above the checkpoint: a dependency walk marks only nodes in every child-closed set containing its root, and the nodes that decode at the checkpoint form such a set, so walks from roots below the checkpoint keep the bound. Every root a record walks is a handle of the export's own records, made before the checkpoint. The queued jobs a record adds name only kept handles, which the assertion's success gives, and a package's conditional facts established during the record are about kept handles and transfer to the rewound arena.

**Errors.** `read` is claimed only on `.Ok`. An input that has already failed is refused by `transaction_ready`. Any other error passes through `transaction_result`, which sets `transaction_failed`, after `read_inner` may have submitted and finished a full batch of earlier jobs (framed by the existing batch theorems). Every later entry then refuses until a rollback, which `Transaction.lean` covers.

**Flush.** `read_inner` ends with `flush`; `flush_ok` and `finish_batch_metalean_sound` settle the queued declarations, which is the point at which the assembly runs. `finish_batch_metalean_sound` gives `DeclMetaleanSound ∨ DiagnosticFallback` for each job, under its worker-provenance premises; `read_sound` carries `¬ DiagnosticFallback` at the current pin, and the premise disappears with the re-pin's cleanup of the diagnostic fallback (`check.rs:84-94`).

## Reuse

- `ParseSoundness`: batch settlement, `DeclStreamStep`, `CheckedWorld`, the stream lemmas.
- `EntryPointsSoundness`: builder framing (`input_*_sound`, `worldAgreesC_of_builder_step`), `finish_package_ok`, `flush_ok`, `M1InputCoupled`. The flush chain reads the name tables without the interning table (`FlushNameTablesOK`), which `read_and_check` relies on.
- `QuotientDeclareSound`, `CheckSoundness.quotient_declare_metalean_sound`: quotient records unchanged.
- `CheckBlock`, `CheckBlockNested`, `InductiveEndToEnd`: generalized over `BlockRecords`.
- `Instantiate.instantiate_levels_ok`: the supplied recursors' readings.
- `Transaction.lean`: `transaction_ready` and `transaction_result`.

## Not covered

`parse/trusted.rs` and `parse/trusted/plan.rs` read trusted flat images, a separate entry point. Index statistics (`KERNEL_INDEX_STATS`) only print.

## Proof order

Pin-independent first:

1. `IngestTablesOK` and the builder records, including `import_node` and `import_compound`.
2. The footprint property of the install-time dependency checks.
3. `record`'s dispatch, `constant`, `clique_member` and `quotient::add`, over the install-level lemmas.
4. The Export branch of `check_block`: supplied metadata, `verify_recs` with the conversion argument, `declare_supplied`, omitted recursors and the partial correspondence.
5. The arena-shrink lemma.

After the re-pin:

6. `commit_inner`, the closure step, `ingestLinesLaw`, the two passes and `read_sound`.
7. `EntryTrace`, `entry_stream_sound`, the conditional corollaries and the terminal theorem for `read_and_check`.
