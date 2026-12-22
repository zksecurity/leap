# Which dependents can skip elaboration?

Adding an ordinary public theorem can rebuild a library even when no importer mentions it. Can leap record enough of what each importer observed to reuse its elaboration with exactly the result of a forced build? How much time survives recording those observations, validating them and checking the cached declarations against the new imports?

## How much work is at stake?

In eight Clean builds and four Strata builds, each adding a fresh public theorem to a central file, leap rebuilt 27 and 52 modules respectively. All 26 and 51 dependents kept their four module digests. Every artifact hash changed. The dependents accounted for 97–99.8% of the sum of module durations. On the ordinary two-module edits the sole dependent was the root, about 80 ms in Clean and 64 ms in Strata with warm caches. Equal digests after the fact tell us where to look. They cannot justify a hit before elaboration.

The history estimate maps 953 file modifications in 210 Clean commits and 3,112 in 267 Strata commits to the 179 and 863 modules in the respective library targets. It excludes added and deleted paths. It uses the pinned projects' import plans, stock Lean reference indexes and per-module durations from eight-core leap builds. A simple proof or line-comment edit is modeled as a change to the full interface alone. Other changes are modeled as public. Apply import visibility and count a module once per build.

| Work removed in the model | Clean, whole commits | Strata, whole commits | Clean, one file at a time | Strata, one file at a time |
|---|---:|---:|---:|---:|
| Dependents outside the transitive graph of recorded module references | 10.3% | 6.5% | 13.7% | 14.2% |
| Dependents without a direct recorded reference, assuming rebuilt readers export unchanged results | 25.4% | 41.8% | 34.3% | 51.3% |
| Prefix of the edited file, assuming cost proportional to lines and unchanged imports | 3.1% | 0.8% | 6.7% | 1.9% |

Each percentage is the reduction in the sum over builds of the larger of the longest import chain by duration and total module work divided by eight. These are scenarios. The histories span different revisions, source lines approximate command costs, and reference indexes omit implicit and negative observations. Neither scheduling delays nor the costs of startup, recording, validation and repacking are included. A single append to a long file can benefit much more from prefix reuse, but editor checkpoints hold live elaborator and kernel state and do not give a new build process a complete artifact prefix.

## What leap already skips

The cache checks the module's source, settings, build identity, tracked file reads and direct artifacts. An interface hit can survive changed artifacts. [The interface code](../../leap/src/build/interface.rs) propagates public, meta, full and legacy traces according to import visibility. It omits absent declarations and erases hidden bodies and proofs for ordinary public consumers. It covers parser state, exported extensions, recursion and visibility, with IR for meta imports. A private import can stop propagation. In the Strata example 61 modules were reachable downstream and 51 rebuilt.

[The checkpoint code](../../leap/src/build/checkpoint.rs) can select a compatible earlier kernel baseline on restricted private edits. It checks reachable bodies and theorem axiom dependencies. When exact imports are required, a cached elaboration can still need a kernel repack. A changed visible declaration can reach many modules through the transitive trace even when their own output is stable.

## What would justify another hit?

Start with ordinary declaration changes. Retain the existing source, options, file, toolchain and visibility checks. Require unchanged ordered import structure, parser and notation tables, extension data, executable metaprogram inputs and initializers unless finer observations cover them. For the remaining inputs, the test is whether the same sequence of queries would receive the same answers in the current environment.

- Cover hits and misses, local and opened namespaces, aliases, overloaded names, generated names and failed alternatives. A new declaration can turn a unique resolution into an ambiguity without appearing in the old result.
- Cover types, bodies, reductions, projections, attributes, priorities and ordered candidate sets. A new instance or simp rule can win a search the old declaration list never mentions. A syntax change can alter the parse before a lookup runs.
- Cover Rust, interpreted and native Lean, cached answers, tasks, diagnostics and linters. A macro can compute a name or enumerate an environment. A whole-map observation depends on the whole visible map. An untracked access or external effect rules out reuse. Lean's extra module uses and editor references alone cannot establish completeness.
- Validate the new import closure, propagate its current traces, repack where required and preserve the kernel's ordinary checks. A successful kernel check cannot establish identical elaboration, warnings or errors.

In Strata, making `varOpen_denote` public has 103 visible dependents on the pinned graph and one recorded external user of the name. In Clean, `validateComponent` has no recorded external users, yet the exposed `validateComponents` calls it. A consumer can observe a changed body by unfolding the wrapper. Even the classification of an edit needs the enclosing scope. In Clean's addition theorems, the namespace ends inside an open `@[expose] public section`, so a plain theorem appended there is public.

## Shadow count

Keep the normal build and compare candidates with forced outputs. Count how many import changes affect only ordinary declarations, how many readers would have to decline, and how much dependent work and kernel repacking remain. Compare diagnostics, failures and all artifact sections. Measure the cost of recording on cold builds and ordinary edits too. A missing observation invalidates the rule even if every sampled output agrees.
