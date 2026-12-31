# Address parity

Compares the vlean addresses of the same declarations under stock Lean and under leap, and finds why they differ.

Build the dump tool inside a vlean checkout. It needs `serde_json` and `eyre` (both workspace dependencies) added to `crates/vlean-import/Cargo.toml`:

```sh
cp dump_addresses.rs VLEAN/crates/vlean-import/examples/
cargo build --release -p vlean-import --example dump_addresses
```

Make one table per toolchain. Without names after the module, an export holds every constant, theorem proofs included, so pipe it: Mathlib's needs 7 GB of memory in the dump tool.

```sh
lake env leanexport MODULE | dump_addresses > stock.tsv    # stock Lean 4.36's own exporter, on its built project
leap export MODULE | dump_addresses > ours.tsv             # after `leap build`
```

- `compare.py stock.tsv ours.tsv [N]` counts equal addresses and lists the causes: declarations whose own content differs, by how many others they reach. It needs a few GB for Mathlib.
- `spread.py stock.tsv ours.tsv` splits user-written from generated names and traces each differing user-written declaration to its causes.
- `termdiff.py stock.ndjson ours.ndjson NAME...` shows where the terms differ. Give it exports of just those names (`MODULE -- NAME...`). It ignores universe levels, so a declaration it prints nothing for differs in those.

`sample/` is a small project with the ways user code gets generated names and proofs into definitions, including `module` files with unexposed bodies. `Sample/Probe.lean` prints what an importing file sees of them.
