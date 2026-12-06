# Changelog

## v0.1.6

- Language server: a file opened by an editor that sends no `dependencyBuildMode` builds its imports first, as stock's server does, instead of leaving them unbuilt. The first open resolves the file's own imports before the rest of the workspace, and the server returns the memory its workspace plan took.
- Stock `.olean` reuse over a Mathlib cache converts the ProofWidgets and ImportGraph widget modules and the modules over them, which v0.1.5 built from source: leap now names the declarations that macros, `deriving` clauses and syntax commands generate as stock Lean does.
- Reaching `maxRecDepth` or `maxHeartbeats` inside a tactic that catches it (`first`, `simp`'s loop check, `decide`) recovers as in Lean.
- `leap build`'s launcher holds 31–40 MiB while the build runs, where it grew to 173–211 MiB in a fresh Mathlib project.
- Pruning the snapshot cache no longer fails when another leap process exits meanwhile.

## v0.1.5

- Stock `.olean` files are reused over imports leap built itself, wherever the compiled interfaces match: many more modules convert in projects that mix the two. Switching a stock-built Clean (over a leap-built Mathlib) to `leap build` takes 204 s, down from 427 s.
- The edit loop on a stock-built project no longer stalls: rebuilding after a one-comment edit of a Clean gadget takes 2.7 s warm, where v0.1.4 took 95 s.
- Calls of Mathlib functions' reduced-arity forms are accepted when stock's and leap's builds agree on them.

## v0.1.4

- `leap build` reuses stock Lean 4.35.0's builds: each `.olean` file Lake takes as up to date (built by stock Lean or fetched by `lake exe cache get`) is converted once, checked by leap's kernel and kept in `~/.cache/leap`, instead of building its module. A file leap cannot verify is skipped with the reason printed, and its module is built from source. All of Mathlib converts.
- `leap build --no-olean` takes no stock `.olean` file: leap builds every module itself.
- Module artifacts are `.oleap` files, loaded lazily: a small `import Mathlib` project starts cold in seconds instead of minutes, and the dependency data on disk is much smaller.
- Lower build memory.
- A module's initializers take effect only in the modules that import it.
- Binary cache hits across checkouts of the same project, with download progress and one cached/built summary line.
- A no-op build after a build takes the cached plan; `leap cache status` counts each file once.
- `leap build` builds the default executables, and `leap exe` is faster.
- Builds of all of Mathlib no longer hang, and a build that runs leap again inside it (a package's build programs) no longer crashes.
- Language server: the first open of a file takes about 2 s, and completion is faster.
- The toolchain shims answer `lean --help`, `lean FILE` and `lake env`.
- Releases install into a versioned layout, and the binary cache is read from the release server's directory of the binary's Lean version (`/cache/4.35.0`).

## v0.1.3

Tagged but not released: its changes reach users in v0.1.4.

## v0.1.2

- Quiet Lake-style progress, Lake-compatible flags and log levels, and the `lean-toolchain` check.
- `leap update` (alias `leap self-update`), with update hints.
- File paths and custom Lake targets as build targets, `--targets-file`, and `leap cache status` / `leap cache clean`.
- The installer replaces an earlier install's elan link; language-server restart fixes.

## v0.1.1

- Mathlib's dependencies download from the release server's binary cache instead of building from source.
- Editor support: a language server for VS Code and other LSP clients, with `lean` and `lake` entry points and the elan toolchain link.
- Live build progress, `leap --version` and `--help`; executables written to Lake's `.lake/build/bin`.

## v0.1.0

- First release: `leap build`, `leap exe` and `leap lean` build Lean 4.35 projects (all of Mathlib, CompPoly, CompStark, the Aeneas library, Clean and veil) from source, with nothing from stock Lean, checked by leap's own kernel.
