# Plan

## Measurements

On a Ryzen with 16 threads, shared with other jobs, so times are rough, with Lean 4.36:

| What | Result |
| --- | --- |
| Riemann hypothesis claim, checked against a locally elaborated statement | accepted; rejected when `Classical.choice` is not permitted |
| Size of a claim | about 446 KB, for the Riemann hypothesis and for a toy theorem alike |
| `vlean verify` | 6.4 s, almost all of it generating verifying keys; the proof check takes about 20 ms |
| Verifying keys, serialized | 1.1 MB, decoded in under 1 ms |
| Full export of the Riemann hypothesis statement | 352 MB, 51,552 declarations |
| The part its address depends on (no theorem proofs) | 11 MB, 4,535 declarations, 182k terms; hashing takes about 6 s |
| Toy theorem proved on top of the published Mathlib proof, CPU only | 4 min 41 s, then 45 s to compose with Mathlib, then 12 ms to open a claim |
| Declarations with the same address in leap 4.36 and stock Lean 4.36 | Init and Std 99.87%, Mathlib from leap's cache 99.73%, Strata's own 97.33% ([method and scripts](address-parity/README.md)) |
| vlean's 36 pinned names in Lean 4.37.1 | 7 have a new address: `autoParam`, `Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`, `String`, `String.ofList` |

## Verifying

Both forms check the final elaborated signature of a complete, named theorem, with its namespace, section variables and universe parameters. `vlean_verify` is refused as a step inside a proof. The claim's path is relative to the source file.

The statement is hashed in leap, without writing an export. The current file's declarations come from the live environment. Imported ones come from the full constants of the built modules: inside a `module` file, the environment shows an imported definition with an unexposed body as an axiom, which has another address.

leap and stock Lean differ in the address of a few definitions, mostly through generated proof lemmas embedded in them. leap's elaborator and vlean's hash format stay as they are:

- A project proves from the export of the toolchain that will verify. The differing definitions are proved again on top of the published library.
- A claim fails to match when its statement depends on a definition that differs. The error says so when the name matches and the address doesn't.
- A leap update can change an address, so a claim over a project's own definitions may need proving again. Address tables are compared between leap releases.

## Trust

One axiom, `VLean.sound`, turns "vlean accepted this statement" into the statement. leap-kernel is extended so that it alone can establish the first part, by verifying the claim. Stock Lean rejects these proofs, which is fine.

The axiom covers the whole step from an accepted claim to the statement: vlean's cryptographic assumptions, and the gap between its formal soundness theorem and an arbitrary Lean proposition.

What the design has to deliver:

- `#print axioms` shows `VLean.sound` once, however many claims are used, and the standard axioms the hidden proofs used.
- Nobody can write a proof of a false statement by hand: without a claim that verifies for exactly this statement, the kernel refuses.
- The axiom is true under a stated assumption about vlean, and leap-kernel's soundness proof is to be extended to say so.
- The proofs survive caching, imports, `leap check` and replay in another process.

The kernel checks a claim once, when the theorem is admitted, and calls a separate, sandboxed verifier process for the cryptography. That process is trusted, not proved. [kernel.md](kernel.md) has the design, [typing-rules.md](typing-rules.md) how vlean's rules compare with metalean's.

**On by default, in one kernel.** A succinct theorem works without any setting, and anything missing is fetched on first use. Users who never check a claim notice nothing. leap-kernel's soundness proof is about this same code:

- **Proved:** soundness and consistency, as for a kernel without the extension, for builds with the extension off in every process and for builds in which `VLean.sound` never appears. Both include the processes that wrote the caches.
- **Not proved:** anything about a build in which `VLean.sound` appears. The proof says nothing about it, not even for the ordinary theorems in it. The goal is a guarantee that rests on vlean's own soundness proof as far as possible, so that its cryptographic assumptions and the verifier program are what remains.

Before this kernel can land in leap:

- No slowdown for ordinary code against the kernel it replaces, in cold start, warm start, checking and peak memory.
- The proof is about the whole changed kernel, because every user gets it, and covers the builds that have no claim.

## Proving

`leap succinct prove` makes one claim for selected theorems, modules or files, and says what to change in the sources. `leap succinct open` writes a claim from what the project has proved already. [succinct.md](succinct.md) has the design.

A theorem whose proof was replaced keeps its address, but its recorded axioms change, and so do those of everything built on it. `vlean attach` puts the authenticated theorems of claims next to a library, so that more can be proved on top, also when only the claim is left.

## What is left

### Proving and Lean versions

- `leap succinct` needs vlean's pull requests [92](https://github.com/zksecurity/vlean/pull/92), [93](https://github.com/zksecurity/vlean/pull/93) and [94](https://github.com/zksecurity/vlean/pull/94).
- A vlean kernel key and a proof of Mathlib for the Lean version that `main` has when the kernel lands, made from the exact release tag. [lean-versions.md](lean-versions.md) has what a version change takes: 4.37 changes only pinned definitions, 4.38 also the kernel's rules, which means work on vlean's circuits and their proofs. `leap-claim-verifier` moves to the vlean commit of that key, which also converts long numerals in names in less than quadratic time ([vlean#93](https://github.com/zksecurity/vlean/pull/93)). Until then such a claim is refused at the 30 s limit.
- `leap export` works over `leap cache get` ([leap#1495](https://github.com/zksecurity/leap/issues/1495)).

### Before the kernel lands

- The proof of Stage 0 in [kernel.md](kernel.md) holds for the commit that lands, which has `main` in it.
- On the commit that lands, the kernel alone against the `main` it is based on, without any claim: Mathlib with one and eight threads, a warm start from an image of Mathlib's size, and the same start with vlean turned off, which scans all names. Each with time, cycles and peak memory.
- leap as a whole on a project without claims: build time, editor start, an edit and peak memory.
- The release build refuses a verifier whose keys don't match the kernel's.
- The release package carries the licence texts of everything that `leap-claim-verifier` links, and every such crate has a licence.
- At a real release build, the size of the published import image is compared with the release before.
- There is a place where users get vlean and Mathlib's proof.

### After the kernel lands

- Fixed-base statement-hash memo in `leap-kernel` (S1 with Key B in [kernel.md](kernel.md) §3.2) to avoid rehashing unchanged imported statements on editor edits above a claim. It changes no wire or cache format and is not a condition for landing.
- leap-kernel's soundness proof for builds with claims: Stages 1 to 3 in [kernel.md](kernel.md).
- Checking claims on macOS. The verifier confines itself with Linux features (a seccomp filter of system calls, and Landlock), so leap's macOS release has none and refuses every claim, saying that claims can't be checked on macOS yet. It needs a sandbox of the same strength there.
