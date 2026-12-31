# Moving vlean to another Lean version

A study with Lean 4.37.1 as the example, on vlean at 5be3cca6.

## Answer in short

- There are two kinds of version change. In a **data bump** the kernel rules vlean implements still fit the new Lean, and only pinned definitions changed. In a **rule bump** the kernel itself or the export format changed.
- **4.37.1 is a data bump plus a small optional rule addition.** 7 of the 36 reserved addresses change, from three changed Lean declarations. The new kernel key differs from the old one in one 64-byte commitment.
- **The Rust side takes minutes and is nearly all generated.** With the new key, 4.37.1 theorems about gcd, bitwise operations, strings, `Rat`, hash maps and `omega` plan with nothing excluded. I proved a gcd theorem (20 s) and an `omega` theorem (84 s) from the empty tree on the CPU, and both claims verify.
- **The proofs under `fv/` are where the work is.** No changed definition needs a new theory, but the witnesses for gcd, bitwise and String copy the old terms by hand, about 25 files contain positions that shift with every bump, and 138,637 lines of recorded answers must be recorded again with a tool that is not in the repository.
- **One verifier build can serve several Lean versions** as long as the rules are the same. A tree still has one kernel key.
- **A new Mathlib proof costs about 42 minutes on one rented GPU machine**, about $1.45 at the documented rate, plus setup and transfer.
- **4.38 is a rule bump**, seen from 4.38.0-rc2: new export format and changed inductive rules.

## What depends on the Lean version

| Place | State | What a bump does |
| --- | --- | --- |
| `tests/lean/*.ndjson` | generated | `tests/lean/regenerate.sh`, one version line to edit |
| `crates/vlean-hash/src/reserved_pins.rs` | generated | example `reserved_addresses`; reproduces the 4.36 file exactly |
| `crates/vlean-join/src/verifying_keys.bin` | generated | `VLEAN_BLESS=1`, test `embedded_keys` |
| `production_key_pins.json`, `judgment-field-probes.txt` | generated | `VLEAN_BLESS=1`, one test each |
| `fv/Proof/{K,L,J,J0/Reference}` data and `K/SetupData.lean` | generated | examples `export_j0_vk` and `export_k_setup`; only after the pins above are blessed |
| `fv/Spec/TermAdmission/Reserved{Nat,String}Data.lean` | generated | `GenerateReserved.lean` |
| `fv/Spec/{Arithmetic,String}Certificate/Data.lean`, `Encoder/Annotations.lean` | generated, generator has version-dependent parts | `GenerateCertificatePrelude.lean`; names con-leche's pin set for 4.36 (`natOpPinSet_v1`) and has an exception list for universe names |
| `catalog-main.tsv` and recorded certificates in the Rust tests | could be generated | the fingerprints contain the pinned addresses |
| Expression numbers in `primitive_pins.rs` (`"fn":569`, …) | could be generated | look the constant up by name instead |
| Tables with positions in the setup data: `EndToEnd/Readback/{Reserved,Pins}`, `Selection/Pins/Table.lean`, about 25 files | could be generated | nearly all positions shift |
| `EndToEnd/Prelude/{Values,Blocks}*.lean` | could be generated | list declarations by number |
| `EndToEnd/Prelude/Facts/*.lean`, 138,637 lines | generated once, **recorder not in the repository** | record again for the changed operations |
| Witnesses in `Proof/TermAdmission/NatWitness*`, `StringWitness*`, `StringReal*` | needs thought | copy exported terms by hand; only the changed ones need work |
| Kernel port: `third_party/lean4-kernel`, `crates/vlean-trace`, K's rules | needs thought | review Lean's `src/kernel` diff |
| con-leche revision in `fv/` | needs a check | needs a pin set that matches the new Lean; the pinned revision already has one for 4.37 |
| Hashes and strings in `fv/verify.py`, `k_provenance/source.sha256`, `nested-rule-sources.json` | by hand, on purpose | update after review |
| Toolchain files: `ci.yml`, `ComparatorFixture`, `examples/`, help texts, docs | by hand | could be one version file read by all |
| leap: `kernel/src/vlean/pins.rs`, messages naming 4.36, claim verifier's pin and axiom addresses, folder `succinct/v<Lean>` | the pins could be generated | generate from vlean's pin file |

`fv/` can keep its own toolchain at 4.36. It proves facts about data from the new Lean and does not have to be built with it. That keeps Mathlib, VCVio and con-leche out of most bumps.

## What breaks for 4.37.1

**Changed addresses:** `Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`, `String`, `String.ofList`, `autoParam`. The causes:

1. The lemma that `gcd`'s recursion decreases now says `n % m < m` directly. In 4.36 it said the same through `InvImage` on a pair.
2. `Nat.bitwise` uses the public lemma `Nat.bitwise_rec_lemma` instead of a private one.
3. `List.utf8Encode` builds its `ByteArray` directly instead of through `List.toByteArray`.

`WellFounded.fix` did change in 4.37 (it goes through `FixGraph` and `Classical.choice`), but it is not part of any reserved address. These operations use `WellFounded.Nat.fix`, whose address is unchanged.

**Rust tests** (ten crates, with the new pins and exports): six tests fail, all because of recorded values or fixed expression numbers. No rule rejects 4.37.1 data.

**con-leche's check of the prelude**, which the string certificate rests on, fails at first and then accepts:

- The proofs in the prelude now use `Classical.choice`, and con-leche compares that axiom with its universe name. The generator renames universes and exempts only `Iff`; `Nonempty` and `Classical.choice` need the same exemption (one line).
- The generator must name con-leche's pin set for 4.37 (`natOpPinSet_v0`).

**Admission proof** (`Proof.TermAdmission.Solution`, 1,212 modules):

16 modules fail, with 26 comparisons, and all others that were reached pass. I found them by putting a `sorry` in each failing comparison and continuing. `StringRealFinal`, near the end, still fails, so the few modules after it were not reached. Every failure is the same kind: a term copied by hand into a witness no longer equals the one from Lean.

- **gcd and bitwise (4 modules):** the decreasing lemma has a simpler statement, so the step from it to the recursion's own form moves to where it is used. `Nat.bitwise` needs its new value. A small new argument.
- **String (12 modules):** `List.utf8Encode` needs a new, shorter witness. 17 declarations such as `Array.push`, `List.concat` and `List.toByteArray` no longer belong to String's address, so I expect most of these witnesses can be removed.

These 16 files have 3,896 lines in total. I did not write the new proofs, so the effort is a judgement: work for a prover with knowledge of the files, not a new soundness argument. The statement of `libraryWitness` can stay as it is.

**Prelude in the end-to-end proof** (`Prelude.Run`): the recorded answers for gcd, land, lor, xor and shiftRight fail; those for div and mod pass. shiftRight fails although its address is unchanged, because the answers refer to declarations by number. `Values4` fails on declaration numbers. `Blocks2` runs into a recursion limit, on a block I did not isolate. The prelude has 364 + 75 declarations instead of 358 + 91.

**Not built:** the end-to-end proof above that. It needs Mathlib, VCVio and hours of machine time. 1,597 of the 2,162 lines of `SetupData.lean` change, so I expect all the position tables to fail. This is inferred, not run.

**Kernel changes from 4.36 to 4.37.1.** Most of the diff is integer types and speed. These matter:

- lean4#15371 expands the major premise of a recursor on structures in `Prop`, such as `And`. I confirmed with a small theorem that the 4.36 kernel refuses it, 4.37.1 accepts it, and vlean excludes it with either key.
- lean4#15373 expands partial constructor applications.

Without these rules vlean stays sound and refuses such theorems. How often they occur in Mathlib isn't known. Adding #15371 changes K, its key, the tracer and an argument in `fv/`.

## Several Lean versions in one verifier

- K's commitment is the only difference between the two key files: 64 of 1,100,830 bytes. Link and both joins are the same.
- A proof shows which kernel key it was made with. A verifier could hold a list with one entry per Lean version: the 64-byte commitment and the reserved addresses, which `wire/layers.rs` compares for initial entries. Claims keep their format.
- When rules change, Link changes too, and the entry becomes two commitments. The joins stayed the same at the last such change.
- A tree cannot mix kernel keys (decision 82 in `DESIGN.md`). So a proof for 4.37 cannot build on the 4.36 Mathlib library; each version needs its own.
- An old claim stays valid for its declaration. It also counts in the new Lean if the theorem's address is the same there, which it is when nothing it depends on changed.
- `fv/` proves soundness for one key. Supporting two means keeping the proof of each supported key, for example by release tag.

My recommendation: a list of accepted keys in the verifier, one library per Lean version, and no mixed trees.

## Cost of a new Mathlib proof

From `docs/gpu-proving.md`, not measured again:

- Mathlib with Init and Std, 739,452 declarations from the empty tree: **2,529 s (42 min)** on one RTX PRO 6000 with an EPYC 9654 (92 logical CPUs), 72 recording workers and a 332,800 MiB host budget.
- At the documented $2.058 per hour that is about **$1.45**. The document's $2.30 includes the RH example.
- Strict verification on the CPU: 944 s more.
- Not included: renting and setting up the machine, making the export, transfer. The machine had 550 GiB of NVMe; an earlier run's registry took about 354 GB.
- There is no documented figure for a CPU-only run.

Export from the Mathlib release tag for the Lean version. The published library comes from a later commit.

## Procedure

**0. Classify (minutes).** Regenerate the exports and the pin file. Read the diff of `src/kernel` between the two Lean versions. If the exports don't import or a rule changed what the kernel accepts, plan a rule bump; otherwise a data bump. Run this against each Lean release candidate, so that a bump never comes as a surprise.

**1. Data bump, Rust side (under an hour of machine time).** In this order:

1. Version line in `regenerate.sh`, then run it.
2. `reserved_pins.rs`.
3. Bless `verifying_keys.bin`, then `production_key_pins.json`, then the field probes and recorded fixtures.
4. `export_j0_vk` for K, L, J and J0. Copy the K files into `fv/`, then run `export_k_setup`, which reads them.
5. Run all Rust tests, and prove and verify a few theorems of the new Lean that use gcd, strings and `omega`.

**2. Data bump, proof side.** Regenerate the five reserved data files, check that con-leche accepts the prelude, update the witnesses whose declarations changed, regenerate tables and recorded answers, review and update the hashes, and run the full verification (about 4 h on GitHub).

**3. Libraries.** Prove Mathlib for the new version, publish it, add the key to the verifier's list, and generate leap's pins.

**4. Rule bump.** Update the vendored kernel, tracer, K's rules, the reference checker and `fv/` first. Then do steps 1 to 3.

## What to build once, so that later bumps are cheap

1. **One script for step 1**, with the Lean version as its only argument. All the parts exist.
2. **The recorder for `Prelude/Facts`** in the repository.
3. **Generators for the position tables**, looking declarations up by name.
4. **Fewer hand-copied terms in the witnesses.** Where a witness only has to equal the exported term, take it from the generated data.
5. **A scheduled job that runs step 0** against release candidates.
6. Small: name the constant in "reserved kernel name at another address for constant 2216". The Lean side asked for it.

Items 1 and 6 are small. Items 2 to 4 decide whether a data bump is routine or a proof project each time.

## Outlook: 4.38

4.38.0-rc2 is a rule bump:

- Export format 3.2.0, which the importer refuses.
- No large elimination of recursive `Prop` inductives such as `Acc` (#13851), and new feature flags on inductives (#16595).
- Byte array literals evaluated by the kernel (#16917).
- Theorems opaque to the kernel (#14896), which vlean already assumes.
- A complete level comparison (#15198) and more eta cases (#15374, #16896).

If leap lands on 4.38, most of the effort goes into rules and their proofs, not into the procedure above.
