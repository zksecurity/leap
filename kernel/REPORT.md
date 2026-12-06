# leap-kernel

A Lean 4 kernel checker for lean4export NDJSON streams, part of leap, a faster Lean stack. It reads the export on standard input, type checks safe, total declarations, installs unsafe and partial plain declarations as uninterpreted entries, and exits 0 to accept, 1 to reject and 2 to decline. At `KERNEL_THREADS=4` it accepts all six main Arena corpora (init-prelude, init, std, cedar, cslib, con-leche) and Mathlib.

On Mathlib (profile-guided release build on a 16-vCPU AMD EPYC Linux VM, `KERNEL_THREADS=4`) it executes **504.3 G user instructions** (all threads), takes **75.6 s** of wall time, and peaks at **6.16 GiB** RSS; the Arena leaderboard's virtual time at 6.0 G instructions/s is about 1.4 minutes. Single-threaded (`KERNEL_THREADS=1`) on the same VM it executes **495.7 G user instructions** and peaks at **5.72 GiB** RSS.

**The whole-executable set-theoretic soundness theorem remains unproved.** Term arenas, universe levels, the generic scope operations and several helpers are verified with Verus; the term store that implements those operations' interface, the evaluator and conversion engine that check declarations, and inductive validation are not. The argument and its limits are below.

## The statement being assessed

The corrected membership condition excludes constants that depend, through their types or values and transitively through other constants, on any unsafe or partial entry or on any axiom except `propext`, `Classical.choice`, and `Quot.sound`. An unsafe or partial entry is excluded even if it has one of those three structural names. Valid declarations and uses of other axioms, including `sorryAx`, remain accepted. The intended model fixes False to the empty set and equality to the truth value of equality of denotations, even though membership of the excluded constants is not asserted.

Dependence includes the constructor expansion of literals. This qualification matters independently of implementation details. `verification/counterexamples/literal-excluded-axiom.ndjson` makes String empty and declares an arbitrary axiom `String.ofList : List Char → String`. Its accepted `bad : False` eliminates the empty string literal. The theorem's written syntax does not explicitly reference that axiom; the literal's constructor reading does. Excluding such implicit dependencies would make the corrected statement false. The example is an acceptance control, not a rejection manufactured to avoid the correction. The exact treatment of all dependencies and extension over excluded declarations remains an open proof obligation.

The universe assumption is ZFC with an ω-chain of Grothendieck universes. Level expressions are interpreted as naturals, including `imax u v = 0` at `v = 0`. Propositions are the two truth values; proof terms use one fixed set marker. The intended semantic argument also needs suitable marker/graph representation conditions. An axiom-free accepted identity/transport input obstructs the stronger reading requiring the same standard graph encoding to work for every externally prescribed proof set. The last section gives that argument explicitly. The finite interpreter uses an admissible ordinal-3 marker; the formal set-algebra lemmas state their representation premises rather than claiming them for arbitrary encodings.

## Build and run

```sh
./build.sh                                   # profile-guided release build
IN=path/to/export.ndjson KERNEL_THREADS=4 ./run.sh
cargo test --release                         # unit tests
python3 tests/regress.py                     # regression oracle, see below
VERUS=.../verus python3 verification/check_formal.py
```

`build.sh` builds an instrumented checker, runs it on the Lean prelude export `pgo/init-prelude.ndjson.gz`, and builds the release binary with the recorded profile. It needs rustup's `llvm-tools` component for `llvm-profdata` and fails if it is missing. The release profile uses thin LTO, one code-generation unit and no overflow checks (see the soundness section for why arithmetic stays in range). mimalloc is the global allocator. `KERNEL_THREADS` sets the number of checking workers; it defaults to the available parallelism.

## Design

### Ingest

A reader thread cuts standard input into 4 MiB blocks at line ends for the committing thread. The committer reads the export's usual layouts (applications, binders, constants, names, each numbered next) directly from bytes into the term store, reading naturals eight digits at a time, and sends every other line through a strict JSON reader (duplicate keys rejected after unescaping, surrogates validated, depth limited) and typed records. Every object must have exactly the members the format defines; an unknown member makes the stream malformed. When standard input is a file, its size bounds the number of expression records and the term tables are allocated once.

The committer resolves export indices, interns names and levels, appends expressions to the term store, checks that every constant a declaration mentions is already declared, validates inductive and quotient packages, and queues plain declarations as jobs. An inductive package's type records must carry the block's own metadata (counts, recursion flags and constructor lists, which fix the constructor order); each recursor record must equal the recursor of that name the block generates, and a package may leave out recursors its declared ones never reduce to. As in Lean's inductive checker, every binder the generator opens drops its outer type annotations (`outParam`, `semiOutParam`, `optParam`, `autoParam`) when the gadget has its canonical definition, so generated recursors are Lean's. A quotient package's `Quot` has at most one `Quot.mk`, `Quot.lift` and `Quot.ind`, declared in the module that declares the `Quot`, or outside any module for a `Quot` outside any module; a declaration, a kernel artifact's replay and a loaded image are checked for it, the replayed primitives with the `Quot`, `Quot.mk` and `Eq` their types name. Input counts (parameters, indices, fields, …) are read as at most `u32::MAX`.

### Terms

Expressions live in append-only arenas with an immutable shared prefix and a private suffix per worker (`verified_arena.rs`, `scope_backend.rs`). Each node has one metadata record beside it: its loose bound-variable count, free-variable bound, universe-parameter flag and a 64-bit mask of the loose variables below 64 it mentions, computed from its children's records with the verified scope combinators when the node is appended. Arena pushes go to the suffix; freezing moves it into the shared prefix.

### Evaluation and conversion

Declarations are checked by normalization by evaluation (`src/nbe.rs`). Values are neutrals (a head—bound variable, local, constant, or stuck projection `s.i`—and a flat contiguous spine of application arguments), closures for λ and Π over environments, the type of a λ (whose body type is inferred on instantiation), sorts, and Nat and String literals. Bound variables entering scope are de Bruijn levels paired with their types. Neutrals and environments are hash-consed, with 64-deep complete cons runs collapsed into flat contiguous frames (`DENSE_FRAME`) for O(1) lookup. Evaluation and inference results are memoized per term and environment: environments are pruned to the variables the term mentions for indices below 64 and for closures up to depth 128 (and whenever the environment is already pruned), while deeper complete environments on non-closure terms use the complete environment itself as the exact cache key.

Weak head normalization unfolds definitions (with their universe instantiation, once per store), reduces recursors (iota, with structure eta on the major premise and K-like rules), quotients, and Nat literal arithmetic, stamping the normal form across every visited neutral on the walk. Evaluation leaves a projection out of a definition application pending as a `Head::Proj` neutral; reducing it normalizes the structure first, so a chain of instance projections resolves in one step. Conversion iterates over steps that replace the compared pair by an equivalent one, with lazy delta by reducibility hints. Two stuck projections `s₁.i` and `s₂.i` of the same structure and field index convert when their receivers `s₁` and `s₂` convert and their spines convert (matching Lean's kernel rule; the projection legality checks remain enforced). For equally headed definitions it first compares the arguments: by structure, up to known equalities and without reduction, then in full, first to last, each pair under a 2,048-step budget that also counts reductions (a probe that runs out inside a reduction is abandoned without recording anything). Arguments that are proofs, or that the definition's value and type never mention, are not compared. It uses proof irrelevance, λ and structure eta, unit types and Nat/String literal expansion. Verdicts are cached per value pair, as are the structural comparisons' findings.

Inference infers from terms into values: the types of applications, neutral spines and structure projections follow the function type's Π telescope syntactically, extending its environment by the arguments and evaluating only the domains to check and the final codomain; arguments the codomain does not mention are not evaluated; constant terms keep their value and type per universe substitution (keyed without substitution for monomorphic constants); a closed term without universe parameters, once checked, is only inferred in later declarations while the worker's store lasts, and relevance signatures per constant let conversion skip proof arguments and skip proof-irrelevance tests for applications known not to be proofs. For a single-argument β-redex `(fun x : D => b) a`, checking infers `D : Sort`, checks `b` under a fresh variable `x : D`, and checks `a : D`; when the inferred body type `bt` contains no rigid variable (`closed`), checking returns `bt` directly instead of evaluating `a` and re-inferring `b` at `a`. This widens acceptance (from rejection or depth-limit decline to acceptance) on well-typed terms whose argument's own type converts with `D` without exposing the same Π head—for example `(fun y : C (Acc.intro x f) => y n) z` with `z : C h` and `C` defined by `Acc.rec` into `Type`, which Lean's kernel also accepts—while the same term with a non-closed body type or inside a multi-argument redex still takes the re-inference path and is rejected. A declaration is checked by iteratively checking its Π type telescope and requiring a sort (Prop for theorems), then checking its value against that type in lockstep across matching `(λ, Π)` binders (falling back to full inference for structured diagnostics on mismatch). Theorems are opaque to reduction.

Hot memo tables use an open-addressing table with packed 64-bit keys (`src/table.rs`), alongside a direct-mapped epoch-cleared Π instantiation cache (`Lossy`) and snapshot-bound dense declaration/metadata tables (`env.rs`, automatically invalidated via `Arc::ptr_eq` on any environment mutation). A worker's store keeps its values across declarations and batches and starts afresh, keeping its tables' allocations (shrinking oversized sparse tables), once its entries exceed 216 MiB.

### Scheduling

During whole-stream NDJSON import, plain declarations are queued and their dependency graph is recorded during dependency checking, while inductive and quotient packages are validated on the committing thread; checking is deferred until end-of-stream (`flush`) so the environment is snapshotted once and all plain declarations are scheduled together in LIFO topological dependency order. Each worker claims a contiguous slice of that order (in 64-job chunks) and steals from the back of the largest remaining worker queue when idle, keeping cache locality warm across neighbouring dependent declarations. Incremental `declare()` calls still submit batches of 32,768 declarations. A successful exit checks the per-job `verified` bitmap at run time to ensure every queued job succeeded. A failing batch reports the error of its first failing job in submission order (re-checking any unverified earlier jobs sequentially on the cold error path), and if an ingest or package error occurs after at least 32,768 queued jobs, queued jobs are flushed first so an earlier declaration's failure and exit code are not preempted.

## Soundness argument and its limits

The engine keeps the premises the supplied soundness sketch needs from the runtime:

- Conversion of λs compares domains and, at the innermost λ, the fully inferred body types; η compares the domain and the type of the other side applied to the fresh variable.
- Proof irrelevance requires the type of one side to be a proposition and the two types to convert.
- Iota and quotient reduction check that the constructor application inhabits the major premise's family instance whenever the family may be a proposition (its universe is not provably positive).
- Literal arithmetic uses big integers only for operations whose definitions satisfy their equation schemas, checked on closed terms by the kernel's own inference and conversion with native arithmetic off (`src/native.rs`, [`native-equations.md`](../ideas/kernel-soundness/native-equations.md)); otherwise literals unfold to constructors. As in Lean, weak head normalization (including of a recursor's major premise) computes an authorized operation whenever both arguments reduce to numerals, whether or not they mention variables, while conversion's lazy delta step computes it only on arguments without variables or under `eagerReduce` and otherwise unfolds the operation's definition. `Nat.pow` and `Nat.shiftLeft` follow Lean's bounds: the count fits in 32 bits and the result in 128 MiB, and beyond them the declaration is declined. Conversion of `Nat.succ a` with a nonzero literal `n` compares `a` with `n - 1` once.
- A K-like recursor reduces only on the constructor its major premise's type forces; when the type forces none, the application is stuck, and the major premise, a proof, is never normalized.
- Unsafe inductive declarations are declined.
- The structural argument probe accepts only identical values, pairs already proven equal, and congruent heads, spines, closures, sorts and literals; it uses no reduction, η or proof irrelevance.
- The engine never declares two values equal by a cache entry that was not produced by a successful comparison; probe failures under an exhausted budget are not cached as inequalities.

Arithmetic stays in range without runtime overflow checks: the verified modules prove their arithmetic, input counts are bounded where they are read (`parse::uint`), store indices are allocated through one checked conversion (`nbe::id`), and every other subtraction in unverified code is preceded by a comparison that guards it. Recursion deeper than 500,000 engine levels is declined; a level takes about 800 bytes of the 1 GiB worker stacks, and real exports reach about 100,000.

Unsafe axioms and opaque constants, and unsafe or partial definitions, receive closed-syntax, universe-parameter and dependency-scope checks, without typing or reduction. Recursive definitions may refer to themselves in their bodies; their signatures must use preceding declarations. Their original kinds, bodies and safety flags remain available for identity and snapshot read-back. The evaluator rejects their use by safe declarations, and prevents their delta unfolding, so no equation schema that needs to unfold them holds.

The acceptance-to-model refinement must distinguish installed entries from checked jobs. `JobReads` retains its safe, total flags; typing certificates in `HistoryChecked` apply only to safe, total source entries. Uninterpreted entries require installation and structural-scope evidence, without a typing or membership claim. The history must retain safety flags, permit the self-dependency of an uninterpreted recursive body, and exclude unsafe and partial entries and their dependent closure from its relevant fragment. In particular, an axiom-only exclusion in `Spec.Clean` is insufficient for admitted unsafe/partial definitions and opaques; these are explicit obligations of the whole-executable theorem.

## Regression oracle and validation

`tests/regress.py` runs inputs whose intended verdict is known independently of this checker, each in its own memory-capped systemd scope:

- the Arena's 226 small tests, with the outcome from their YAML files;
- con-leche's 496 end-to-end fixtures (github.com/leanprover/con-leche at `e3fd221`), with con-leche's own expectations; where con-leche gives no verdict, this checker must decline or run out of time or memory too;
- langbench-eval's 104 soundness-bug witnesses and the 2 official-kernel findings: safe False proofs must be rejected; those that declare unsafe or partial constants may be declined instead. `tests/catalog-acceptances.tsv` records the five inputs whose only False claims are uninterpreted unsafe/partial entries, which must be accepted;
- 2 slices of CompPoly (`tests/slices/`, made by `tests/slice.py`): `KoalaBear.sextic_trace_chain` and `Montgomery.Native64x4.subLimbs_borrow_eq_one_iff`, proofs by computation over a Lean 4.35.0 environment, which must be accepted within the timeout.

`tests/deviations.tsv` lists the con-leche fixtures where this checker deliberately differs, each with its reason. In short: recursor records must equal the generated recursors (con-leche installs its own and ignores the stream's) and type records the block's metadata; auxiliary recursors are identified by name and nested occurrences structurally, as in the official kernel, where con-leche identifies them up to definitional equality; malformed streams are rejected; custom axioms are ordinary declarations; `Empty` and `And` are not pinned; and a few accepts rest on proof irrelevance or level equivalence where con-leche declines or rejects.

`tests/lean-deviations/` holds inputs where this checker deliberately differs from Lean's kernel. Theorems are opaque to reduction, so a recursor whose major premise is a theorem can remain stuck. In `opaque-theorem-major.ndjson.gz` (source `Gate.lean`), from Lean 4.35's `tests/elab/kernel_is_prop_issue.lean`, Lean converts `GateP` and `GateQ` by unfolding `Issue.gateB._proof_1` to `Acc.intro …` and accepts `Issue.gateT`, which this checker rejects. In con-leche's `iff_rec_opaque.ndjson`, this checker and con-leche reject `Iff.opq_use` because `Iff.rec` stays stuck on the theorem `Iff.opq`. Stock Lean unfolds `Iff.opq` to `Iff.intro` while reducing the major premise, so the recursor reduces to `Nat.zero` and Lean accepts the theorem.

`tests/polymorphic_iota_eta.rs` declares `polyRecursorAtVariable`, which holds only if `Poly.rec` reduces at a variable `h : Poly.{u}`, where `Poly.{u} : Sort u` has one fieldless constructor. As in con-leche, a structure's major premise is η-expanded for ι only when the instance's result sort is never zero, so the recursor stays stuck and this checker rejects the definition. Stock Lean declines the expansion only at a sort that is definitely `Prop`, and accepts it.

The checker bounds its evaluation depth by a fixed limit (`DEPTH_LIMIT` in `src/nbe.rs`), not by Lean's `maxRecDepth` option. Lean 4.35's `tests/elab/kernelMaxRecDepth.lean` expects `(kernel) deep recursion detected` for a definition nested 8000 deep under `maxRecDepth 256`; this checker accepts it. That is a difference in resource limits, not in typing.

The checker checks every declaration it is given: Lean's `debug.skipKernelTC` option has no counterpart, so Lean 4.35's `tests/elab/kernelProjSname.lean`, which installs a declaration unchecked under that option, does not carry over.

Projections out of indexed families are refused, also for one-constructor inductives that are not structures. Lean's elaborator emits such projections in Lean 4.35's `tests/elab/inductive_rec_proj.lean` (`f2_1`, `f2_2`, `f3_1`, `f3_2`), which Lean's kernel accepts and this checker rejects; Lean intends to remove them (lean4#14977).

Unsafe and partial signatures are not typed (above), so an unsafe axiom with an ill-typed signature, such as `a.1` for an axiom `a : A` with `A : Prop` not a structure, is accepted, where Lean 4.35's kernel reports `(kernel) invalid projection`. Marked safe, the same declaration is rejected. Such entries stay outside the relevant fragment.

The suite passes all 830 cases. The unit tests (44) cover the JSON reader, the ingest fast path against the general reader, the hash table, the arithmetic equation schemas, and finite-model checks of inference and conversion.

On the suite without the slices, sokonanoda (revision `9a021b6`, with the Arena's flags) passes 714 of 828. It accepts 81 inputs that must be rejected: 58 con-leche fixtures, among them recursors with a K flag their inductive does not admit, swapped or missing recursor rules and large elimination from a nested Prop inductive, and 23 soundness witnesses, mostly counterfeit or redefined axioms and `False`, which its all-axioms mode admits. It exits with an internal error on 12 inputs, among them forged Nat and String literal packages.

## Measurements

Instruction counts are user-mode instructions of the whole process (`perf stat -e instructions:u`) for the profile-guided release build (`./build.sh`) on a 16-vCPU AMD EPYC Linux VM (31 GiB RAM); the Arena leaderboard ranks by `KERNEL_THREADS=4` user instructions at 6.0 G instructions per second. Peak memory is the process's maximum resident set (`/usr/bin/time -f %M`).

| Input | Threads | Instructions | Wall time | Peak memory |
| --- | ---: | ---: | ---: | ---: |
| init | 4 | 26.2 G | 4.3 s | 1.75 GiB |
| init | 1 | 23.6 G | 11.3 s | 0.67 GiB |
| Mathlib | 4 | 504.3 G | 75.6 s | 6.16 GiB |
| Mathlib | 1 | 495.7 G | 214.1 s | 5.72 GiB |

For comparison on the same VM, the pre-optimization baseline on `main` executed 29.0 G instructions (1.82 GiB) on `init` at 4 threads and 624.8 G instructions (7.05 GiB) on Mathlib at 4 threads (613.6 G / 5.91 GiB at 1 thread), and `main` prior to Steps H–J executed 501.8 G instructions (80.0 s, 6.97 GiB) on Mathlib at 4 threads and 492.7 G (5.91 GiB) at 1 thread.

Measured separately on an earlier baseline host, three proofs by computation from verification projects on Lean 4.35.0, each checked in a slice export of its dependency closure (`tests/slice.py`) at `KERNEL_THREADS=1`, net of the same slice with the proof replaced by an axiom; the official kernel is the Arena's `official` checker (Lean 4.34.1) on the same slices:

| Declaration | Instructions | Official kernel |
| --- | ---: | ---: |
| CompPoly `KoalaBear.sextic_trace_chain`, a 258-step `by rfl` over KoalaBear field arithmetic | 0.048 G | 0.22 G |
| CompPoly `Montgomery.Native64x4.subLimbs_borrow_eq_one_iff`, `omega` over `UInt64` limbs | 0.020 G | 0.091 G |
| CompStark `CompStark.Iop.wideBatch5Statement_secureRo`, `decide +kernel` | 7.5 G | 26.1 G |

All three depend on literal arithmetic: without native `Nat.mod`, which unfolds to its definition on every use, none of the three checks finishes within 60 seconds.

## What the semantic argument would prove

The proof program follows the supplied sketch without treating agreement with Lean as soundness. For a dependency-closed relevant environment, universe valuation and satisfying local assignment, the interpretation needs three connected properties:

1. Successful full inference/checking establishes well-denotedness, a denoted type, and membership of the term in that type.
2. Successful conversion preserves denotations in the cases where a caller uses that fact. Common-type premises supply the proof/data separation needed when either term could be the proof marker.
3. Reduction preserves well-denotedness and non-proof denotations under the premises actually checked by the reduction rule.

A declaration-by-declaration construction then assigns definitions their values, theorem proofs the marker, approved axioms their valid set interpretations, inductives their fixed points, and recursors functions satisfying their computation equations. This would establish the corrected membership assertion and the fixed meanings of False and equality. None of these three entire executable relations has yet been refined and proved for all Rust branches, caches and callers.

The scope proofs provide a part of this induction for the code that manipulates terms. Declaration checking evaluates terms into values instead of substituting into them, so the scope engine serves inductive validation, quotient setup and the term-level checking interface. There, under its store interface, lifting, single and simultaneous substitution, and free-variable abstraction preserve the unfolded tree, The storage that implements that interface for the checker (`scope_backend.rs`, which keeps a node's metadata in one record) and the evaluator, its environments and caches have no corresponding proof.

Universe comparison, normalization, scope checking, allocation and substitution use actual production bodies with natural-valuation statements. In particular, a successful sufficient comparison is valid for every natural assignment, including zero branches of `imax`. Normalization and substitution preserve those readings. Conservative parameter flags justify only the skips their contracts state. They do not by themselves prove every caller has a valid paired expression/level store.

The set-algebra models use ISet/IMap rather than finite containers. Product/lambda lemmas cover application membership, beta, eta, collapsed proof functions, the empty domain and proof/data separation. Lambda congruence has the common body-membership premise: bare untyped body equality is insufficient when an empty-domain lambda collapses to the marker. The runtime compares fully inferred body types at the innermost lambda/eta level; outer telescope levels compare domains. The finite interpreter retains a counterexample to omitting that premise.

Logical lemmas establish uniqueness of inhabitants of truth values, emptiness of False, equality introduction/elimination, propositional extensionality and choice. Quotient lemmas cover equivalence closure for arbitrary relations, representative-independent lifting, dependent proposition induction and proof irrelevance. These results have explicit hypotheses; they are not already a refinement of `quotient.rs` or every conversion shortcut.

For data inductives, a strictly positive accessible constructor operator has a least fixed point inside a sufficiently closed universe, with injective tagged constructor tuples. Mutual and nested families need a simultaneous construction and a proof of the implemented translation/restoration. Proposition-valued fibres instead use truth values and the allowed elimination restrictions. The abstract fixed-point and fold-constancy lemmas are checked. The positivity validator, generated types/rules/flags, nested restoration, and their correspondence to that construction are still unproved. Comparing supplied recursors against an internal generator does not prove the generator semantically correct.

Iota on a family whose level may be zero needs more than equality of proposition-valued result types. The runtime checks the normalized constructor application fully and compares the family, universe instances, parameters and indices against the expected major premise. Quotient reductions at source levels that may be zero have an analogous guard. The premise's universe, rather than a proof's normalized constructor universe, controls the guard. These checks are retained by the optimizations; the full semantic case analysis remains to be connected to the executable.

Nat/String literals use their constructor forms. Binary arithmetic is enabled only after the installed definition is checked to satisfy its equation schemas. This avoids assuming equations merely from names such as `Nat.add`. The native right-shift implementation has an unbounded digit/word proof with explicit BigUint API models. The transfer from the checked schemas to the arithmetic equations still needs its proof. No consistency or correctness of the official kernel is assumed to prove those equations.

## Completed formal coverage

The gate (`verification/check_formal.py`, Verus `0.2026.10.18.7d82994` with Rust 1.99.1) runs in leap's CI for every change to `src/verified_*.rs` or `verification/`, and in every nightly; each run records its checks, logs and source fingerprints in `verification/results/verus.json`. It passes all 150 checks on the current sources: 26 positive proof roots and 124 semantic negative controls. It uses immutable source snapshots, pinned tool fingerprints, minimum positive-result counts and semantic negative controls. Compiler errors, verifier crashes, resource exhaustion, timeouts, zero verified functions, inert edits and missing roots are not successful negative controls. The parser for verifier results has its own regression tests. Source/wrapper files reject proof holes or added assumptions, except for the explicit general-purpose-library specification files. One of them, `verification/verus/std_arc.rs`, specifies `Arc::get_mut` and the kernel's one exclusive borrow, `arc_exclusive_mut`: it panics unless `Arc::get_mut` succeeds, so when it returns its result is the pointee, written back when the borrow ends. That it returns rests on the owner's lease count, which Verus does not see; each caller in the arena and the interner asserts the zero count and public owner it tested, and negative controls remove each test. Verus proves those callers relative to the alias invariant the lease discipline keeps, not that the borrow is exclusive. The actual function-body macros erase contracts and ghost assertions without replacing executable algorithms.

Counts below include imported results rechecked by each root. They overlap and are not a count of independent theorems.

| Positive root | Verified results | Main boundary |
| --- | ---: | --- |
| polynomial comparison (`production`) | 10 | Sufficient universe comparisons under all natural valuations |
| universe normalization | 56 | Actual level AST/arena, prefix and valuation premises |
| level scope | 16 | Actual parameter-occurrence checking |
| level store/substitution | 95 | Allocation, validated hints, max/imax, valuation substitution and identity |
| scope index operations | 9 | Exact natural index/count relations |
| arbitrary right shift | 18 | Four explicit BigUint arithmetic API specifications |
| arena | 10 | Actual immutable-prefix/private-suffix storage; one Arc API model |
| primitive cache | 14 | Injective 96-bit tuple encoding and exact primitive-key map semantics |
| interner | 16 | Ownership/freeze behavior; hints have no semantic hash invariant |
| node equality | 30 | Exact immediate descriptions; explicit BigUint equality/clone APIs |
| structural comparison/spines | 59 | Acyclic immutable AST; exact syntax, Π tails, head, arity and argument order |
| empty universe arguments | 7 | Exact sequence through construction, access and cloning |
| inline arguments | 9 | Exact sequence through inline/heap operations and slice borrowing |
| metadata | 96 | Exact shapes and free-variable bounds |
| driver helpers/schedule model | 16 | Actual count/error/status helpers; abstract all-schedule model |
| substitution model | 34 | Unbounded trees, binders, readings and block/single scope identities |
| DAG model | 47 | Prefix, unfolding, metadata and cache lemmas |
| abstraction model | 57 | Exact free-variable abstraction and reading correspondence |
| shared scope engine | 91 | Actual generic traversal under its interface contracts |
| lambda model | 2 | Common-type/separation and extensionality premises |
| product model | 9 | Explicit representation, membership and domain premises |
| quotient model | 22 | Equivalence, representative and proposition premises |
| fixed-point model | 10 | Abstract monotone family/operator premises |
| fold-constancy model | 4 | Recursor/proof-fibre hypotheses |
| logical model | 14 | Truth-value, equality, choice and elimination premises |
| marker obstruction | 3 | Conditional representation obstruction; inhabited example |

These statements constrain arbitrary future edits to the covered bodies, assuming the statements and verification infrastructure retain their meaning. The negative controls exercise wrong indices, reversed comparisons, false positivity, wrong hashes/hits, stale caches, broken prefix handling, unchecked hints, incorrect flags, argument loss/reordering, wrong telescope classification and missing model hypotheses. This is stronger than comparison with a reference checker on examples. It remains narrower than a theorem about the entire executable.

## Trust and remaining obligations

The proof components rely on Verus, its translation and erasure, Z3, vstd's models, Rust ownership/Arc/collection semantics, and the compiler, OS and hardware. Profiles for the profile-guided build are numerical hints, not proof certificates. General arithmetic, hashing and allocation rely on their libraries (`num-bigint`, `rustc-hash`, `memchr`, `mimalloc`, std).

Missing, rather than assumed:

1. A semantic proof for the evaluator: that evaluation, weak head normalization, conversion and inference, with every memo table and fast path, satisfy the three properties above under the premises their callers supply.
2. The fixed-point construction for actual inductive, mutual and nested packages, and the correspondence of the generated recursors, positivity and universe restrictions, projections, structure η and quotients to it.
3. The exact axiom-dependency exclusion and environment-extension argument, and the transfer from the checked arithmetic schemas to the arithmetic equations.
4. A whole-process theorem from arbitrary input bytes and every thread setting to the membership, False and equality statements.

Design choices drew on other checkers of the Lean Kernel Arena, in particular sokonanoda's engine and scheduling and con-leche's fixtures and their rationale; no code was copied.

## Marker and graph-encoding qualification

The marker qualification can be sharpened into an obstruction if “fix a set •” means **every externally prescribed marker with fixed standard graph encoding**. `marker-identity.ndjson` is a 62-record, axiom-free export accepted under threads 1, 2 and 16. It contains only the following ordinary definitions/theorems (membership of constants is all the argument needs; it does not assume definitions denote their bodies):

```lean
def modelIdentity (A : Type) (a : A) : A := a
theorem modelForward (A : Type) (a : A) (P : A → Prop) :
    P a → P (modelIdentity A a) := fun h => h
theorem modelBackward (A : Type) (a : A) (P : A → Prop) :
    P (modelIdentity A a) → P a := fun h => h
```

With Kuratowski graphs, set d₀ = ∅, d₁ = {∅}, A = {d₀,d₁}, and choose • to be the graph of the identity function on A. This marker is a finite set in the universes, differs from A and is not an element of A; therefore A belongs to Sort 1. Write S for Sort 1. The type of modelIdentity denotes a dependent function set on S: the fibre A → A contains four distinct graphs, so not all its fibres are truth values. Membership forces modelIdentity's value to be a graph g on S, not • (its domain S contains at least A and the two truth values, whereas • has domain A). Thus f = g(A) is one of the four graphs A → A.

Choose the predicate graph Q on A with Q(d₀) = {•} and Q(d₁) = ∅. It belongs to the denotation of A → Prop and is not •. Nonemptiness of a Π reading implies nonemptiness of every fibre, in both branches of the task's Π definition. Therefore membership of modelForward and modelBackward forces the two displayed implications to have nonempty readings at every admissible A, a and P.

If f differs from •, ordinary graph application gives f(dᵢ) ∈ A. Forward at d₀ forces Q(f(d₀)) nonempty, hence f(d₀) = d₀. Backward at d₁ forces Q(f(d₁)) empty, hence f(d₁) = d₁. This makes f the identity graph •, a contradiction. If f is •, the special application rule gives f(d₀) = f(d₁) = •. Whatever set X the untyped reading assigns to Q(•), forward at d₀ forces X nonempty and backward at d₁ forces X empty. This is again a contradiction, independently of how out-of-domain graph application is totalized.

`verification/verus/marker_obstruction.rs` checks the algebraic core in three results without extra assumptions or unwind bounds. For arbitrary value type V, encode(x,y) represents a graph on two distinguished points a,b. Suppose the proof marker equals encode(a,b), proof application always returns the marker, and a non-marker graph returns its two components. A predicate distinguishing a and b cannot be preserved in both directions by any of the four graph candidates. If the candidate is the marker, both observations query the same value; otherwise the observations force its components to be a and b, making it the marker after all. A concrete natural-number encoding satisfies all these representation laws, so the premises are inhabited. Three negative controls drop the marker collision, proof-application law or predicate orientation and fail verification. This is a checked abstract algebra obstruction, with the full connection to the ZFC graph example given in the preceding paragraphs; it is not a verified construction of the complete universes or full constant-membership interpretation.

Consequently the proof development's choice of a suitable marker/representation is material. This is not a rejection test for the checker: the three declarations are valid and must accept. This valid input is also retained as an acceptance control, rather than weakening completeness to evade the obstruction. The obstruction concerns the stronger interpretation that the same fixed graph encoding must work for every arbitrary proof set. Allowing the model construction to choose a suitable marker (as the finite interpreter's ordinal-3 choice does), or explicitly supplying appropriate representation conditions, avoids this particular obstruction. The remaining executable proof obligations still exist under that intended interpretation.
