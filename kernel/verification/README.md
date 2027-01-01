# Kernel correctness proof

The typed checking engine in `leap-kernel` targets Lean 4.37. Lean 4.36.0 checks the proof of its soundness and consistency, with zero admitted proof steps (`sorryAx`) in any end theorem or anywhere in the proof library.

The [coverage rule](ASSUMPTIONS.md#which-histories-are-covered) applies to the whole build, including every process that produced its reused caches and snapshots. Every caller in Leap and the standalone `leap-kernel` binary run the kernel with succinct vlean certificate checking off, with no command-line switch to enable it. A build satisfies the rule if vlean stays off throughout. Direct Rust API callers can also enable vlean or mix modes if no kernel state contains a declaration named `VLean.sound` when a call returns, even as a pending declaration.

The proof gives three results for each covered build.

- **Soundness.** Under the documented assumptions, every safe declaration the kernel [accepts](ASSUMPTIONS.md#what-a-successful-check-means) follows Lean's typing rules, as formalized in [metalean](https://github.com/intgrah/metalean).
- **Set-theoretic model.** If every safe axiom is one of Lean's three standard ones, the proof gives a set-theoretic model in which every proposition proved in that environment is true.
- **Consistency.** Under the same conditions, the environment cannot prove `False` ($\forall P : \mathrm{Prop},\, P$). Even when other declarations use `sorryAx`, each [dependency-closed part](ASSUMPTIONS.md#consistency-of-part-of-an-environment) using only the standard axioms remains consistent. Such a part keeps declaration order, the dependencies of its safe declarations and the required built-ins.

The model and both consistency results assume a strictly increasing infinite sequence of inaccessible cardinals.

The proof covers the typed kernel interface that the Leap toolchain calls. The standalone `lean4export` NDJSON reader and its export checking path, used to compare with other checkers and in the regression suite, sit outside it.

Leap's elaborator, error recovery (which can install a named axiom in place of a rejected proof), unsafe and partial definitions, completeness, performance, termination, and release-binary matching also sit outside scope. See [Assumptions and evidence](ASSUMPTIONS.md) for the full trust boundary and how to inspect a build.

## Headline theorems

The single-session theorems in [Theorem.lean](refinement/layered/Layered/Theorem.lean) cover one process running the extracted Rust checking engine:

```lean
theorem kernel_sound (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    AdmitsAcceptingAndRejectingRuns (Runs b) ∧
    ∀ (tr : Transcript), Runs b tr → SoundTranscript tr

theorem kernel_consistent (b : BuildIdentity) :
    ∀ (tr : Transcript), Runs b tr → ConsistentTranscript tr
```

The single-session [`Runs b`](refinement/src/LeapRefinement/Statement/Runs.lean) requires the extracted kernel image, the host and caller rules and the [coverage rule](ASSUMPTIONS.md#which-histories-are-covered). The single-session consistency and predecessor typing theorems need no separate `StdLibAndImagePremises b` argument. That argument covers the extracted image and the modeled standard-library laws.

- **Non-vacuity.** The engine admits an accepting and a rejecting single-session run with vlean off. [A separate example](refinement/src/LeapRefinement/Statement/NonVacuous.lean) (`non_vacuous_good_on`) accepts `def D : Type := Prop` with vlean on, including a successful flush.
- **Sound transcripts (`SoundTranscript`).** At every prefix of the call history, each input has a well-formed metalean environment that realizes its [settled safe declarations](ASSUMPTIONS.md#what-a-successful-check-means) in order. The theorem covers [inspections](ASSUMPTIONS.md#inspections) that read kernel state (`nameKey`, `getLevel`, `getNode` and successful `getDecl`) and [positive query answers](ASSUMPTIONS.md#query-contexts) under their stated conditions. Each qualifying dependency-closed part has a well-formed, consistent environment.
- **Whole-environment consistency and set-theoretic model (`ConsistentTranscript`).** At every prefix and on every input, if every accepted safe axiom is one of Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice` at their standard types), the accepted declarations are realized by a well-formed environment with no closed term of type `∀ P : Prop, P` (`Consistent`) and a Metalean set-theoretic model (`HasSetModel`, relative to Metalean's inaccessible-cardinal axiom):

```lean
def HasSetModel {ζ : Sigs} (E : Env ζ) : Prop :=
  ∃ m : Env.Model.{0} E,
    ∀ {ℓ : Nat} {e₁ e₂ T : Expr ζ ℓ 0}, E[.nil] ⊢ e₁ ≡ e₂ : T →
      ∀ ls : Fin ℓ → Level 0,
        m.atoms[![]]⟦e₁{ls}⟧ = m.atoms[![]]⟦e₂{ls}⟧ ∧
        m.atoms[![]]⟦e₁{ls}⟧ ∈ m.atoms[![]]⟦T{ls}⟧
```

The [multi-process theorems](refinement/layered/Layered/MultiProcessTheorem.lean) give soundness and consistency for covered families of processes sharing committed module sections and bootstrap snapshots. Both take `StdLibAndImagePremises b` (the extracted image and modeled standard-library laws). The accepting and rejecting runs in `KernelSoundConclusion` are the same single-session examples. They do not witness a process family.

```lean
theorem kernel_sound (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    KernelSoundConclusion b

theorem kernel_consistent (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    ∀ (F : List Transcript) (W : ArtifactProvenance F),
      FamilyRuns b W → ConsistentFamily F W
```

[Multi-process builds](ASSUMPTIONS.md#multi-process-builds) must trace imports and snapshots back to their producers without cycles. Both results allow one explicit alternative, a BLAKE3 collision between distinct committed sections anywhere in the family.

Both interfaces also export `kernel_constant_prefix_typing`. For some valid handle interpretation, each fresh safe axiom, definition, theorem or opaque constant in the [settled list](ASSUMPTIONS.md#what-a-successful-check-means) has typed readings of its type and any body over the declarations before it. This includes declarations settled together. The multi-process version uses the same [family-wide coverage rule](refinement/src/LeapRefinement/Statement/MultiProcessSoundness.lean), takes `StdLibAndImagePremises b` and has the same collision alternative. The interpretation and family import renamings need not match another theorem's witnesses.

## Layers

$$\text{Rust source} \xrightarrow{\text{Charon + Aeneas}} \text{Extracted Lean} \xrightarrow{\text{Refinement}} \text{metalean rules} \xrightarrow{\text{Set model}} \text{Truth \& Consistency}$$

| Layer | Role | Location |
| --- | --- | --- |
| **Rules** | Lean's idealized typing rules in metalean, extended with nested inductive blocks and generalized structure eta | [metalean](metalean/Metalean) |
| **Metatheory** | Diagonal definitional inversion, unique typing, weak-head subject reduction, and set-theoretic model soundness and consistency | [metalean](metalean/Metalean) |
| **Lean value kernel** | Value-based specification kernel in Lean, proved sound against the metatheory's contract | [Checker/Value](metalean/Metalean/Checker/Value) |
| **Refinement** | Aeneas translation of the Rust crate into Lean and end-to-end proofs at Leap's typed kernel interface | [refinement](refinement) |

The Lean value kernel is a proof device, not a checker to run: it needs no speed and no input format of its own. It mirrors the Rust kernel's evaluation strategy (values, closures, and result reuse) without its memory representation, so its lemmas match the shape the Rust postconditions need. The Rust kernel is not proved to simulate it (the two may choose different reductions, and the Rust kernel's caches have no counterpart in it), and its prototype `lean4export` reader sits outside the soundness theorems.

The kernel is written to fit the proof, not the other way round: the proof defines what a sound kernel must check, and checks shown unnecessary are removed from the engine.

## Theory

Mario Carneiro's [Lean4Lean](https://arxiv.org/abs/2403.14064) ([digama0/lean4lean](https://github.com/digama0/lean4lean)) poses three numbered conjectures for its typing judgment (unique typing, definitional inversion, and strengthening) and notes that nested inductive types and structure eta made Carneiro's 2019 Lean 3 soundness proof no longer directly applicable.

Upstream [metalean](https://github.com/intgrah/metalean) (copied at `8b370d94`) scaled the domain-theoretic method of *Definitional Inversion, Without Normalisation* ([arXiv:2607.13662](https://arxiv.org/abs/2607.13662)) to an idealized Lean calculus with universe polymorphism, proof irrelevance, quotients, single-sort large-elimination structure eta, and non-nested mutual inductives. It proved diagonal definitional inversion, unique typing, weak-head subject reduction, and set-model consistency (assuming inaccessible cardinals), all with zero `sorry`s.

Building on upstream metalean with zero `sorry`s, Leap adds a substantial extension of the domain-model soundness proof and set-theoretic consistency model to cover nested inductive types across `Type u`, `Prop`, and polymorphic `Sort u`.

Leap also generalizes structure eta (across `Sort u` and non-recursive mutual blocks) and adds relative model soundness for standard-axiom fragments. Upstream's inversion and unique-typing proofs carried over almost unchanged, while weak-head subject reduction was extended to the new reduction rules.

Within metalean's calculus, this gives proved counterparts of Lean4Lean's unique-typing conjecture and of the two diagonal parts of its definitional-inversion conjecture, plus a mechanized set-theoretic consistency proof covering supported nested inductives and generalized structure eta.

### Set-theoretic model

In [`Metalean.model_sound`](metalean/Metalean/SetSemantics/Consistency/RelativeSoundness.lean), every closed typing derivable in a well-formed environment with a set model holds at every ground universe instantiation, and `Expr.falseTy` is uninhabited:

```lean
theorem model_sound {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) (m : Env.Model.{u} E) :
    E.Con ∧ (¬ ∃ e : Expr ζ 0 0, E[.nil] ⊢ e : Expr.falseTy) ∧
    ∀ {ℓ : Nat} {e T : Expr ζ ℓ 0}, E[.nil] ⊢ e : T →
      ∀ ls : Fin ℓ → Level 0, m.atoms[![]]⟦e{ls}⟧ ∈ m.atoms[![]]⟦T{ls}⟧
```

The general form [`Metalean.soundness`](metalean/Metalean/SetSemantics/Soundness.lean) proves the same for open typings and typed equalities under every valuation satisfying the context. Because `Sort 0` denotes the two-element set of truth values, an inhabited proposition literally denotes true in the model.

Assuming a strictly increasing infinite sequence of inaccessible cardinals (`Cardinal.exists_inaccessibles`), `Metalean.classical_model_exists_setSupported` extends any model along a well-formed sequence of declarations whose inductive blocks are supported and whose axioms are limited to `propext`, `Quot.sound`, and `Classical.choice` (or already provable). `Leap.Statement.kernel_consistent` (and `Leap.Statement.MultiProcess.kernel_consistent`, with its BLAKE3-collision alternative) export such a model directly via `HasSetModel`, while `kernel_sound`'s consistency proof constructs such a model for each accepted dependency-closed part using only those axioms.

### Inductive coverage and open questions

In a covered history, the refinement proof establishes metalean's support predicate for every settled safe inductive block. The consistency theorems need no separate support assumption.

Examples of safe inductive declarations that stock Lean 4.37 accepts and Leap can decline or reject include the following.

- Constructor fields whose positivity requires a recursor or quotient reduction, or a projection outside the supported cases (see [deviations.tsv](../tests/deviations.tsv)). The checker can expose a field through nested projections of fully applied constructors of data structures. It checks the entire field type again after each reduction.
- Nested blocks triggering Leap's ordinary-group cycle or own-prefix guards, its auxiliary index-level check, or (only for `Prop`/`Sort u` blocks nesting through an already-nested container) its zero-rank check.
- Raw declarations relying on stock's late checking of constructor parameter domains or dropped nested parameters in an environment that already contains the new constructors and recursors.

Outside the proof: strengthening has no counterpart in upstream metalean or this fork, off-diagonal no-confusion (such as `Sort` vs `forallE`) is not stated as a separate lemma, and neutral/spine inversion, Church-Rosser (bypassed by domain semantics), termination, normalisation, and completeness are not proved. See [REFERENCE.md](REFERENCE.md) for exact metatheory theorem names, source files, and inductive guards.

### Relation to other verified checkers

Formally verified Lean 4 kernels follow two main proof strategies (see also [kernel/README.md](../README.md#relation-to-other-verified-checkers)). One line of work, [con-leche](https://github.com/leanprover/con-leche) and its ports ([con-ron](https://github.com/leanprover/con-ron), [con-agua](https://github.com/leanprover/con-agua), and [con-panqueque](https://github.com/flamingoponderado/con-panqueque)), proves directly that accepted declarations have a set-theoretic model, bypassing an abstract typing judgment.

Those checkers also verify their `lean4export` parser over the input bytes (with file reading and worker scheduling assumed or left to a small trusted driver or harness), and `con-agua` verifies its emitted x86-64 assembly under Kraken semantics to remove `rustc`/LLVM and the Lean runtime from its trusted base.

The second approach, pioneered by [Lean4Lean](https://github.com/digama0/lean4lean) and [metalean](https://github.com/intgrah/metalean), verifies a checker against a formal typing judgment and its metatheory. `leap-kernel` builds directly on metalean, extends its metatheory and set model to nested inductives and generalized structure eta, and puts that proof on a fast production kernel in safe Rust that checks real projects such as Mathlib.

## Extraction and trusted code base

The refinement proof translates the `leap-kernel` Rust crate into Lean 4.36.0 using zkSecurity's forks of Charon and Aeneas. Charon extracts `rustc` MIR into LLBC for Aeneas and for Leap's opaque-source checks, plus a second drop-elaborated MIR pass for guard-drop and staging-lock checks. Aeneas translates that LLBC into Lean definitions against `Aeneas.Std`.

| Component | Pin |
| --- | --- |
| Rust (for Charon) | `nightly-2026-09-17` (`rustc 1.100.0-nightly`, with `rustc-dev`, `llvm-tools`, `rust-src`, `miri`) |
| Charon | [zksecurity/charon-pp](https://github.com/zksecurity/charon-pp) at `90d3f8dc4cce1bfc0be93af508ead6afee833492` (`charon 0.1.308`, 5 commits over upstream) |
| Aeneas | [zksecurity/aeneas-pp](https://github.com/zksecurity/aeneas-pp) at `9197b3f6554f9e376013ce15a65cf3917d6ff401` (134 non-merge commits over upstream) |
| Lean + Mathlib | `v4.36.0` (root manifest overrides `aeneas-pp`'s standalone `v4.36.0-rc2` pin) |

**`rustc`, `charon-pp`, `aeneas-pp`, and `Aeneas.Std` remain in the trusted code base.** Neither Charon nor Aeneas is formally verified, so an extraction bug or an unsound `Aeneas.Std` model could break correspondence between the compiled binary and the proved Lean image. Five controls narrow this surface without removing the tools from the trusted base:

- **Opaque call preservation:** `aeneas-pp` removes the duplicate-call merging pass, and every extraction runs a two-read control test confirming repeated identical opaque calls stay distinct monadic binds.
- **Micro-pass audit:** [REPRODUCE.md](aeneas/REPRODUCE.md) §5 documents a static audit of all 62 pass-list entries and post-list stages in `aeneas-pp` under Leap's extraction flags.
- **Drop, lock, and opaque-source checks:** the translation script checks drop-elaborated MIR for guard drops, staged drops, staging locks, and verifier session ownership on returning paths, and checks LLBC against opaque-source rules with control tests.
- **Release codegen parity:** both Charon passes run with `-Cdebug-assertions=no` and `-Coverflow-checks=no`, matching release builds.
- **Verbatim output and digests:** generated Lean files are copied with no post-extraction rewrites, checked against external templates, and stamped in `Generated.stamp` with sources, `translate.sh`, and generated-file digests. `audit/check-image.py` recomputes those three digests and separately checks the linked ABI fingerprint against `FunsExternal.lean` (see [REFERENCE.md](REFERENCE.md) for the script and file list).

To reproduce the extraction after installing the pinned toolchain and building `charon-pp` and `aeneas-pp`:

```bash
(cd kernel/verification/refinement && lake env true)
CHARON=/path/to/charon AENEAS=/path/to/aeneas kernel/verification/aeneas/extract-refinement.sh
git diff --exit-code HEAD -- kernel/verification/refinement/generated/Kernel/
python3 -I kernel/verification/audit/check-image.py HEAD
(cd kernel/verification/refinement && lake build)
```

After replacing the generated kernel files and stamp, `extract-refinement.sh` also refreshes the closure inventory and generated host files (`pagekinds`, `instructions`, `rules`, `bodies`, `boundary`, `pure`) and regenerates `TwinPagesRelCore.lean` and `TwinPagesRel.lean` at the 20,000-heartbeat budget. The post-build audit (`audit/run.sh` via `audit/fixtures/pages-rel.py`) reruns `scripts/gen_pages_rel.lean` at 20,000 heartbeats and fails if either committed file differs byte for byte.

See [REPRODUCE.md](aeneas/REPRODUCE.md) for the full extraction instructions and micro-pass audit.

## Checking the proof and audit

From `kernel/verification/refinement/`:

```bash
lake build LeapRefinement Layered ReleaseAudit
lake env lean -DmaxHeartbeats=20000 scripts/end_walk.lean
bash ../audit/run.sh OUT ""
```

- **Axiom and sorry audit:** `ReleaseAudit` and `scripts/end_walk.lean` check every theorem across the proof libraries against the permitted library boundary and confirm zero `sorryAx` dependencies.
- **Pinned statement manifest:** the build compares elaborated types, predicate bodies, and constructor fields reachable from exported claims against the reviewed manifest (`audit/contracts/expected.tsv`), catching unintended statement drift.
- **Independent replay and negative fixtures:** `audit/run.sh` runs prebuild integrity checks (`check-image.py`, import checks, statement-file checks), `lake build`, negative audit fixtures, and `leanchecker --fresh` replay. It resolves the matching proof toolchain pins through elan, runs the stock checker by absolute path, clears inherited `LD_LIBRARY_PATH` and `LD_PRELOAD`, and records the Lean version and hashes of the executables and Lean shared libraries in `OUT/build/toolchain.log`.
- **Release coverage:** production coverage helpers verify supplied call lists against the modeled session and multi-process alphabets, while [release consumer inventories](consumer-inventory/README.md) pair compiler captures with executable digests. See [REFERENCE.md](REFERENCE.md) for registered audit claims and library boundaries, and [Assumptions and evidence](ASSUMPTIONS.md) for applying the theorems to a shipped build.

## Design notes

Paper proofs and architecture notes live under [lab/ideas/kernel-soundness/](../../lab/ideas/kernel-soundness):

| Document | Topic |
| --- | --- |
| [Metatheory of nested inductives](../../lab/ideas/kernel-soundness/nested-inductive-metatheory.md) | Extending metalean's rules and domain model to nested inductive blocks |
| [The calculus boundary](../../lab/ideas/kernel-soundness/calculus-boundary.md) | Which Lean features live in the calculus vs what the kernel translates away |
| [The kernel contract](../../lab/ideas/kernel-soundness/kernel-contract.md) | Operation obligations, cache invariants, and checks proven removable |
| [A set model for nested inductive blocks](../../lab/ideas/kernel-soundness/nested-inductive-consistency.md) | Positivity and universe conditions for nested inductive consistency |
| [Admission of inductive blocks and quotients](../../lab/ideas/kernel-soundness/inductive-admission.md) | Step-by-step specification of inductive and quotient admission checks |
| [The end statement](../../lab/ideas/kernel-soundness/kernel-end-statement-leap.md) | Full specification of `kernel_sound`, `kernel_consistent`, and their multi-process companions |
| [Production applicability](../../lab/ideas/kernel-soundness/production-applicability.md) | Call-boundary and release-coverage conditions for shipped Leap builds |
| [Trusted base and assumptions](../../lab/ideas/kernel-soundness/stateful-layer-premises.md) | Detailed inventory of modeled libraries, host rules, and axioms |
