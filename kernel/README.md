# leap-kernel

`leap-kernel` is Leap's kernel: a fast Lean 4 kernel in safe Rust, with a [machine-checked proof](verification/README.md) that it is sound and consistent. Leap uses it to check every declaration it builds and every `.olean` it converts.

- **Sound:** under the [documented assumptions](verification/ASSUMPTIONS.md), every safe declaration it [accepts](verification/ASSUMPTIONS.md#what-a-successful-check-means) in a [covered history](verification/ASSUMPTIONS.md#which-histories-are-covered) follows Lean's typing rules, as formalized in [metalean](https://github.com/intgrah/metalean).
- **Consistent:** in a covered history with only Lean's three standard safe axioms at their standard types, you can't prove `False`, and every proposition you prove is true in a set-theoretic model (assuming inaccessible cardinals).
- **Fast:** it checks all of Mathlib in under 30 seconds on the [Lean Kernel Arena](https://arena.lean-lang.org/), using 4 threads. The official kernel takes 11 minutes.
- **The real thing:** the proof is about the optimized Rust code that Leap runs, not a slower reference version.

The proof covers the kernel as Leap calls it, through its [Rust API](#rust-library-api), for every covered history. Every caller in Leap and the standalone `leap-kernel` binary run the kernel with succinct vlean certificate checking off, with no command-line switch to enable it. A history satisfies the [coverage rule](verification/ASSUMPTIONS.md#which-histories-are-covered) if vlean stays off across the build and every process that produced its reused caches and snapshots. Direct Rust API callers can also enable vlean or mix modes if no kernel state contains a declaration named `VLean.sound` when a call returns, even as a pending declaration.

For [multi-process builds](verification/ASSUMPTIONS.md#multi-process-builds), both guarantees assume that distinct committed sections have distinct BLAKE3 hashes. The standalone command-line reader for exported files is outside the proof's scope. The [proof page](verification/README.md) has the exact statements and assumptions.

## Theory

[Lean4Lean](https://arxiv.org/abs/2403.14064) ([digama0/lean4lean](https://github.com/digama0/lean4lean)) posed key metatheory conjectures for Lean 4 and noted that nested inductives and structure eta made Carneiro's 2019 soundness proof no longer directly applicable.

Upstream [metalean](https://github.com/intgrah/metalean) had already proved diagonal definitional inversion, unique typing, weak-head subject reduction, and set-model consistency for non-nested mutual inductives with zero `sorry`s.

Building on metalean with zero `sorry`s, Leap adds a substantial extension of the domain-model soundness proof and set model to nested inductive types (across `Type u`, `Prop`, and `Sort u`) and generalized structure eta. Upstream's inversion and unique-typing proofs carried over almost unchanged, while weak-head subject reduction was extended to the new rules.

In [covered histories](verification/ASSUMPTIONS.md#which-histories-are-covered), the consistency theorem includes every safe inductive block the Rust engine accepts. See [verification/README.md#theory](verification/README.md#theory) for the Lean theorem snippets, full breakdown, open questions, and narrow admission corner cases.

## Relation to other verified checkers

Verified Lean 4 kernels follow two main proof strategies. [con-leche](https://github.com/leanprover/con-leche) and its ports ([con-ron](https://github.com/leanprover/con-ron), [con-agua](https://github.com/leanprover/con-agua), and [con-panqueque](https://github.com/flamingoponderado/con-panqueque)) prove directly that accepted declarations have a set-theoretic model, bypassing an abstract typing judgment.

Those checkers also verify their `lean4export` parser over the input bytes (with file reading and worker scheduling assumed or left to a small trusted driver or harness), and `con-agua` verifies its emitted x86-64 assembly to remove `rustc`/LLVM and the Lean runtime from its trusted base.

[Lean4Lean](https://github.com/digama0/lean4lean) and [metalean](https://github.com/intgrah/metalean) instead go through a formal typing judgment and its metatheory, laying the groundwork `leap-kernel` builds on. `leap-kernel` follows this second approach, extends metalean to nested inductives and generalized structure eta, and puts that proof on a mature, fast production kernel in safe Rust that checks real Lean projects such as Mathlib.

## Standalone checker

Besides the library Leap links, the crate builds a standalone command-line checker for [lean4export](https://github.com/leanprover/lean4export) NDJSON streams, used to compare with other checkers, such as those on the Lean Kernel Arena, and by the regression suite.

```sh
./build.sh                                          # profile-guided release build
IN=export.ndjson KERNEL_THREADS=4 ./run.sh          # check an export
cargo test --release                                # unit tests
python3 tests/regress.py                            # regression oracle
python3 tests/threads.py                            # same output with one checking thread and several
```

The command-line checker reads a [lean4export](https://github.com/leanprover/lean4export) NDJSON stream on standard input and exits 0 to accept, 1 to reject (invalid declarations or malformed or truncated NDJSON), 2 to decline (unsupported features or resource limits), or 3 on internal or process failures that leave no verdict (startup errors, thread-creation failures, input-stream I/O errors, caught panics, or an internal batch mismatch).

Unsafe and partial definition records whose `all` list names several constants form one mutual block (like `Declaration::MutualDefinitions`), with their records following each other consecutively in `all` order. Safe definition records sharing an `all` list are separate declarations, as in Lean.

The tests require Python 3.10+ and the stock Lean toolchain installed by `elan toolchain install "$(cat verification/refinement/lean-toolchain)"`. The bundled `leanexport` writes declaration closures for `tests/`, and Python builds malformed records and mutations. Both `cargo test` and the regression oracle cache generated inputs under `target/fixtures/`, keyed by the generator and source contents. The PGO build uses the same toolchain to export `Init.Prelude`, while an ordinary `cargo build` needs only Rust.

| Path | Contents |
| --- | --- |
| [`src/`](src) | The checker: ingest, term store, NbE evaluator and conversion, inductive types, quotients, and parallel checking (see [API.md](API.md)) |
| [`verification/`](verification) | Machine-checked Lean 4.36.0 soundness, set-model, and consistency proof for the typed checking engine, with zero `sorry`s (`metalean/`, `refinement/`, `aeneas/`) |
| [`verification/metalean/`](verification/metalean) | [metalean](https://github.com/intgrah/metalean) (Apache-2.0, copied at `8b370d94`), extended here with nested inductives and generalized structure eta |
| [`tests/`](tests) | Regression oracle (Arena, con-leche, soundness witnesses, `deviations.tsv`) and the check that verdicts and errors do not depend on the thread count |

The kernel does not have to match Lean's kernel exactly: the goal is a kernel that is sound, complete and practically as powerful as Lean's. Being stricter than Lean on inputs no elaborator produces is fine; rejecting anything real code needs is not.

As in stock Lean, inspecting only the head of a `Nat.succ` chain whose predecessor values contain no bound variables (`Head::Var`) can require an initial pass over the whole chain. After a successful scan, Leap marks the visited successors so that peeling the chain can reuse the check, while a fresh prefix still counts the full suffix.

When the kernel detects a cycle in weak-head reduction during a speculative probe, it abandons the probe and checking can continue. Outside a probe, the reduction reports a heartbeat timeout if the budget is finite, and with unlimited heartbeats it reports `non-terminating weak-head reduction`. If that error reaches the command-line checker, it declines the declaration (exit status 2).

Nat numeral checks enforce `LEAN_NAT_MAX_SIZE` (default 128 MiB), read once per process with stock Lean 4.36's base-10 `strtoull` rules (inherited by `kernel-worker`, while native schema verification stays fixed at 128 MiB). Like Lake, Leap excludes `LEAN_NAT_MAX_SIZE` from build cache keys, and raising the ceiling can let the kernel or worker run out of memory.

## Rust library API

Leap calls `leap-kernel` directly through its typed Rust interface without export indices or JSON:

```rust
use leap_kernel::{
    declaration::{Declaration, Safety, Signature}, env::Hints,
    parse::Input, term::{Node, Univ},
};
use std::num::NonZeroUsize;

let mut input = Input::new(NonZeroUsize::MIN, false);
let name = input.str_name(0, "PropAlias");
let one = input.level(Univ::Succ(0));
let ty = input.node(Node::Sort(one));
let value = input.node(Node::Sort(0));
input.declare(Declaration::Definition {
    signature: Signature { name, params: vec![], ty },
    value, hints: Hints::Abbrev, safety: Safety::Safe,
})?;
input.flush()?;
```

- **Typed declarations and transactions:** Intern names, levels, and de Bruijn expressions on an `Input`, submit declarations with `declare` (ordinary safe declarations queue until `flush`), and wrap tentative work in nested `checkpoint` / `commit_checkpoint` / `rollback` transactions.
- **Bootstrap images and frozen bases:** Persist and memory-map committed module-artifact replays (`write_bootstrap`, `load_bootstrap_mapped`) or share immutable base states in memory across sessions (`freeze`, `thaw`) with no per-object decoding or rehashing at load time.
- **Import roots:** Run isolated `importModules` / `mkEmptyEnvironment` environments in dedicated root views that publish nothing and isolate protected builtin spellings.

See [API.md](API.md) for the full Rust API reference, handle lifetimes, structured diagnostics, binary snapshot format, and import-root semantics.
