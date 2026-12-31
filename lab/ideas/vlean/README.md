# Succinct proofs in Lean

This folder integrates [vlean](https://github.com/zksecurity/vlean), which proves Lean kernel checking succinctly, into leap. A user replaces the proof of a theorem with a small file, and leap accepts the theorem after verifying that file. Zero knowledge comes later: vlean has no hiding today.

The code is on two branches of leap until it is ready to land: `vlean-kernel-main` has the kernel extension, and `vlean-main` has everything else on top of it. [plan.md](plan.md) lists what has to be done before.

## Goal

1. **Verifying.** A Lean file states a theorem and points to a claim file instead of giving a proof. This is what humans read, so the syntax, errors and `#print axioms` output must be polished and legible. Both forms exist:

   ```lean
   succinct theorem riemannHypothesis : RiemannHypothesis from "rh.vclaim"

   theorem riemannHypothesis : RiemannHypothesis := by
     vlean_verify "rh.vclaim"
   ```

2. **Trust that means something.** Everything downstream shows that it rests on vlean, ideally as a single axiom such as `VLean.sound`. That axiom has to say something true. An alias for `sorryAx` is not acceptable.
3. **Proving.** A coding agent that reads our docs can make any part of a Lean project succinct: one theorem, several related ones, a module. Work is shared between related theorems and between runs. Flexibility in real projects comes before a minimal interface. The prover writes to an output file the caller names and leaves the sources alone.
4. **Speed.** Verifying is fast enough to run in every build and in the editor.

vlean's kernel circuit pins the primitives of Lean 4.36. On `main`, with Lean 4.37, a claim is refused when its statement rests on one of the seven definitions that differ, and the error names it. [lean-versions.md](lean-versions.md) has what it takes to move vlean to another version.

## How vlean works, as far as this needs it

- A declaration has an **address**, a hash that covers its name, its type, the value of a definition, and the addresses of everything these mention. The address of a theorem covers its name and statement only, so replacing its proof changes no address downstream.
- A **publication** is one proof for a whole tree of declarations. It can extend another publication, such as the one for Mathlib, without proving that one again.
- A **claim** contains the final proof and openings for selected declarations with the axioms each depends on. One claim can open many theorems, and all of them share its one proof.

## Documents

- [plan.md](plan.md): the design in short, measurements, and what is left before and after landing.
- [kernel.md](kernel.md): how `leap-kernel` admits a claim, what its soundness proof covers, and how it is to cover claims.
- [succinct.md](succinct.md): `leap succinct`, the command that makes claims.
- [typing-rules.md](typing-rules.md): how vlean's typing rules compare with those of leap's soundness proof, and which could be relaxed.
- [lean-versions.md](lean-versions.md): what moving vlean to another Lean version takes.
- [address-parity/](address-parity/README.md): scripts that compare vlean's addresses under leap and stock Lean.
