# Policies

How leap is versioned, branched and kept compatible with Lean, and why.

## What leap is

leap is an alternative toolchain for Lean, as Bun is for Node.js. It should make the same things work as stock Lean, but there is no reason to copy stock Lean's behaviour everywhere.

## Versions and releases

A release tag is `<lean version>-<major>.<minor>`: the Lean version leap builds, then leap's own version, e.g. `4.36-0.9` for leap 0.9 building Lean 4.36. There are no patch releases: a fix ships as the next minor version, e.g. `4.36-0.10` after `4.36-0.9`.

When a new release goes out, it will support at least one (the current latest) Lean version, plus optionally some older Lean versions that we still support with ongoing improvements. All the Lean versions that take part in such a leap release get the same leap version.

A leap version is released for all maintained Lean versions together: `main`'s and those on the list of old-version branches below. It carries the same fixes and improvements on each of them, except for changes that only concern one Lean version.

Lean's patch releases (`4.37.0`, `4.37.1`) share one leap release as long as Lean's own code is the same in them. leap follows the patch version the project pins.

A planned release is the commit of `main` that the nightly run of a set date tests, once that run is clean. The nightly of the day before is the cutoff:

- **Before the cutoff,** every change that is ready lands and is part of the release, whatever its size or risk. A change is ready when it is approved, tested and measured and has nothing else to wait for, such as another change or an open decision. It also goes in if it is still in the merge queue at the cutoff.
- **Between the cutoff and the release's nightly,** the risk of a change decides whether it still goes in. Fixes and low-risk changes do. A change that is kept out lands right after the release's nightly has started.

If the release's nightly isn't clean, what it found is fixed and the next clean nightly makes the release.

## Branches

`main` builds the newest released Lean version. When `main` moves to a new Lean version, the previous one continues on a `lean-X.Y` branch. The next Lean version is being prepared on the `next` branch before its release; it tracks upstream Lean developments and adapts to them quickly.

We maintain an [explicit list of old-version branches](release/old-branches.txt) that still receive `main`'s general improvements by merging them in. Typically that list will have length 0, 1 or 2.

Improvements and speed/memory optimizations target `main`, and `next` keeps merging them. Regular large-scale speed, memory and coverage regression tests monitor both `main` and `next`. For older version branches, we run only coverage regression tests, and only when such a branch changes.

Changes flow in one direction. A change that isn't specific to one Lean version lands once, on `main`, and `main` is merged into `next` and into every maintained old-version branch after each landing. A change that only concerns one Lean version lands on that version's branch. Old-version branches are never merged into `main`.

When `main` moves to a new Lean version, the old-version branch starts from `main`'s last commit before the move. It then merges the move itself with `git merge -s ours`, which records it as merged but keeps the old version's files, so that later merges of `main` bring only what came after. That skips everything in the move, so `next` may be ahead of `main` only by what its Lean version needs; this is checked before each move.

The only changes that specifically target old-version branches are when they need critical correctness fixes. That means, even as an old-version branch merges `main`, we don't validate that the speed improvements that helped main also help that old-version branch.

Each branch's kernel implements the kernel rules of that branch's Lean version, and only those: every leap release ships its own kernel build for its Lean version. `next` carries its Lean version's kernel rule changes on top of `main`'s kernel until it becomes `main`, and when `main` moves to a new Lean version, the previous version's branch keeps the kernel rules of its version.

Work for the next Lean version goes straight onto `next`. When `main` moves to a new Lean version, `next` starts on the one after it the same day and follows Lean's `master` in small steps. While `next` holds a version that is ready but not yet released by Lean, work for the version after it goes onto a temporary branch, which moves to `next` when `main` moves.

Changes to the kernel may land on `next` before their proof is finished. The proof has to be finished before `main` moves to that version.

## Compatibility

What works with stock Lean should work with leap: projects build, proofs check, programs and tools run. A difference is worth fixing when it breaks a project or affects soundness; differing from stock Lean isn't a bug by itself. leap doesn't match Lean's internal details, such as the unique IDs of free variables, metavariables and universe names, auxiliary declaration numbering, private name mangling and the shapes of proof terms, unless a difference breaks building a project.

leap ports a Lean component whole, from Lean's source: every branch, option and error path, with no special cases that only make one test pass. A shortcut for one piece of Lean behaviour is only worth adding when many users rely on that behaviour; one that only speeds up the build of a single project, such as Mathlib itself and not its users, doesn't qualify.

## Deliberate differences from stock Lean

These are the ones that matter most:

- **Theorems are opaque to the kernel, and projections out of indexed families are refused.** Stock Lean 4.36 and 4.37 unfold theorems in the kernel and allow projections out of single-constructor inductive types with indices. Upstream Lean has merged both changes for 4.38 ([lean4#14896](https://github.com/leanprover/lean4/pull/14896), [lean4#16595](https://github.com/leanprover/lean4/pull/16595)), and leap follows them.
- **Published definitions are always kernel checked.** Stock Lean can skip the kernel check of a definition through `debug.skipKernelTC` or `addDeclWithoutChecking`. leap still checks every safe, total definition it publishes, so nothing unchecked enters an environment.
- **Kernel heartbeats count only work done.** leap's kernel charges heartbeats for the checking work it performs and adds no timeouts to match stock's counts. A check that times out in stock Lean can complete within the same budget in leap.
- **A refused inductive declaration leaves nothing behind.** When a metaprogram catches the error of a refused inductive declaration, stock Lean can leave its namespace and a placeholder axiom in the environment; leap leaves neither.
- **`grind` skips printing hidden pattern suggestions.** With `grind.param.codeAction` off, leap infers the same patterns and picks the same theorem, but a project's custom printers do not run for discarded suggestion text. This can save heartbeats. Attribute suggestions and enabled parameter suggestions still use Lean's printers.
- **Mathlib's update hook is skipped.** After an update of a project that depends on Mathlib, stock Lake runs Mathlib's `post_update` hook, which downloads Mathlib's builds for stock Lean. leap has its own cache (`leap cache get`) and leaves out the hooks of a dependency whose package is named `mathlib`. If you set `MATHLIB_NO_CACHE_ON_UPDATE` yourself, the hook runs and reads the value as with stock Lake. The hooks of all other packages run.
- **`IO.rand` repeats in builds.** Where leap elaborates a file, `IO.rand` starts from the same seed each time, so that commands and tactics that draw random examples draw the same ones in the next build. Programs start from a new seed in each run, and `IO.getRandomBytes` is random everywhere.
