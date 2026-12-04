# leap

leap is a faster Lean 4 toolchain written in Rust: its own parser, elaborator, meta layer and kernel. It builds Lean 4.35 projects from source in place of `lake build`, with results compatible with stock Lean's.

This is an internal preview. Expect rough edges and tell Gregor what breaks.

## Install

```sh
curl -fsSL https://leap.mitscha-baude.at/install.sh | sh
```

This installs the latest release into `~/.leap` and puts `leap` on your PATH (open a new shell afterwards). To install a specific release: `curl -fsSL https://leap.mitscha-baude.at/install.sh | sh -s -- v0.1.0`.

Requirements: Linux on x86_64 with AVX2 (x86-64-v3), `git`, a C compiler (`cc`) and `nm`. You don't need Lean, elan or Rust: the release brings everything leap reads, including its own build of Lean core and the LLVM tools it compiles native code with. A release is @COMPRESSED@ compressed and @UNPACKED@ installed; a Mathlib project's first build downloads Mathlib's prebuilt dependencies (@DOWNLOAD@), and `~/.cache/leap` then takes @CACHE@ (measured for @TAG@).

## Use

In a project whose `lean-toolchain` is `leanprover/lean4:v4.35.0`:

- `leap build [TARGET…]`: builds the targets (the default targets when none is named), as `lake build` does. Targets can be library/executable names, custom Lake targets, module names, or `.lean` file paths. Dependencies, Mathlib included, come from leap's prebuilt cache when it has them; otherwise leap converts the up-to-date `.olean` files that stock Lean 4.35.0 built or `lake exe cache get` fetched (see What works), and builds the rest from source. Either way they are kept in `~/.cache/leap`. `leap build --no-olean` takes no stock `.olean` file: leap builds every module itself. Messages print as Lake prints them, and the exit status is 1 when a module fails.
- `leap exe NAME [ARG…]`: builds the executable NAME and runs it with the arguments.
- `leap lean FILE`: builds a workspace module or standalone `.lean` file and prints its messages.
- `leap update` (alias `leap self-update`): installs the latest release, updates the `elan` `leap` toolchain link, and reports the version change (`--check` checks without installing, `--prune` removes older releases, `leap update vX.Y.Z` installs a specific release).
- `leap cache status` / `leap cache clean`: inspect or clear cached build data under `~/.cache/leap` (keeping installed toolchains).
- `leap -d DIR …`: runs the command in the project at DIR instead of the current directory.

Keep `lean-toolchain` as it is. leap reads the project's lakefile and manifest the way Lake does.

A new Mathlib project: `lake new NAME math` takes Mathlib's master, which needs a newer Lean than 4.35, so its `lake exe cache get` fails. Pin Mathlib to the 4.35 release in `lakefile.toml`, in its `[[require]]` entry: `rev = "56a005855ea17e0b0958f73ec801ae140b0a1679"` (Mathlib v4.35.0), keep `lean-toolchain` at `leanprover/lean4:v4.35.0`, and run `lake update`.

## Editor

leap ships `lean` and `lake` entry points and a Lean 4.35 language server that works with the standard VS Code extension (`leanprover.lean4` / `vscode-lean4`) and other LSP clients.

1. **Link leap as an elan toolchain.** If `elan` is installed when you run `install.sh`, the installer links `~/.leap/current` as the `leap` toolchain automatically. If you installed `elan` later or unpacked a release tarball manually, link it once:

   ```sh
   elan toolchain link leap ~/.leap/current
   ```

2. **Build the project once with leap** so leap's module artifacts for the project's imports are ready:

   ```sh
   leap build
   ```

3. **Switch the project to the `leap` toolchain** without modifying `lean-toolchain`:

   ```sh
   elan override set leap
   ```

   (Alternatively, you can write `leap` in `lean-toolchain`.)

4. **Open the project in VS Code** with the `leanprover.lean4` extension installed. If VS Code was already open on the project, run `Lean 4: Restart Server` from the command palette. Diagnostics, file progress, Infoview goals/widgets, hover, go-to-definition (including Lean core sources), completions, symbols, references, rename and incremental re-elaboration run on leap.

To switch a project back to stock Lean:

```sh
elan override unset
```

Then run `Lean 4: Restart Server` in VS Code.

Because `elan` links `leap` to `~/.leap/current`, `elan update` does not update leap; run `leap update` instead (then `Lean 4: Restart Server` if VS Code is open).

## What works

- Builds of real projects from a clean checkout and an empty cache, with nothing from stock Lean: all of Mathlib, CompPoly, CompStark, the Aeneas library, Clean and veil. Their declarations, public interfaces, environment extension entries and messages match stock Lean's; proofs are checked by leap's own kernel.
- Lean core with its compiled IR, and Lean's test suite (all of it runs; a handful of tests are recorded deviations from stock).
- Projects with native code: `extern_lib`, `moreLinkObjs` and precompiled modules; executables.
- Reusing stock builds: in a project that stock Lean 4.35.0 built, or whose dependencies `lake exe cache get` fetched, `leap build` converts each `.olean` file Lake takes as up to date instead of building its module. Each conversion is checked by leap's kernel, happens once and is kept in `~/.cache/leap` for every project. A file leap cannot verify (another Lean build, a changed or truncated file) is skipped with the reason printed, and its module is built from source. All of Mathlib converts; later builds take the conversions from the cache.
- Every release passes a nightly run of all of the above.

## Speed and memory

Measured on 8 CPUs, full cold builds, against stock `lake build` on the same machine:

- Wall time: about 1.0–1.6× faster than stock on CompPoly, CompStark and Aeneas; about 1.4× on all of Mathlib (49.5 against 70.6 minutes).
- Peak memory: below stock on CompPoly, CompStark and Aeneas. A cold build of all of Mathlib peaks near 14 GiB against stock's 5 GiB, so build Mathlib on a machine with at least 16 GiB.

The targets are memory below stock everywhere, then 5× stock's speed.

## Not yet

- macOS and other platforms; Lean versions other than 4.35.
- Prebuilt dependencies exist only for Mathlib's v4.35.0 (56a005855e) and the packages below it: a project on another Mathlib converts its stock `.olean` files when `lake exe cache get` fetched them, and otherwise builds it from source on its first build (about 50 minutes on 8 cores).
- Handing builds back to stock: leap writes its own module artifacts, not `.olean` files, so stock Lean and Lake can't use what leap built (leap does reuse stock's `.olean` files, see What works).
- Lake commands other than building and running executables, such as `lake env`, `lake test` and `lake script`.

## Releases and upgrades

Run `leap update` (or `leap update --prune` to also remove older versions from `~/.leap/toolchains`) to upgrade to the latest release in place; your `elan` `leap` toolchain link and editor setup stay connected. Each release records its artifact format in `metadata.json` next to its tarball, and `CHANGELOG.md` says what each release changed. Artifacts built by a release with a different format are rebuilt on first use. To uninstall, delete `~/.leap`, `~/.cache/leap` and the PATH line the installer added to your shell profile.
