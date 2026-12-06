# Evaluator Refinement Library (`Probe.*`)

Standalone Lean library (`Probe.*`) for the evaluator refinement proof over the whole-crate
Aeneas extraction of `leap-kernel` (`Kernel.nbe.*` and `Kernel.check.*`). It is not imported
from `LeapRefinement.lean` and keeps the generated kernel image out of git.

## Modules

- `Probe.Mutual`: extracts `MutualTuple`, `instCCPO_mutual`, `stepFn_all`, `stepFn_all_mono`,
  and per-component projections, step definitions, definitional equations, and CCPO admissibility
  lemmas from `Kernel.nbe.reduction.Engine.scoped_whnf.mutual`, plus `eval_mutual_induct`.
- `Probe.Tactics`: CCPO admissibility automation (`admissible_spec`, `admissible_struct`) and
  monadic stepping tactics (`mstep`, `mstep_ok`, `mstep_skip`, `mstep_contra`, `err_done`,
  `engine_ext_refl`).
- `Probe.Decode`: logical world `EvalWorld`, monotone world extension `WorldCompat`,
  predecessor-scoped `EnvDeclSound`, `NoFutureRefs`, exact `MetaWF`, all-four-shape `EnvDenotes`
  with concrete examples, `EnvIndexInv`, `RepR`, `StoreExtends`, `StoreCore` (`StoreCore.monoWorld`),
  and the shared operation postconditions.
- `Probe.Contracts`: `CachesInv`, `StoreInv`, `StoreInv.transport`, `EngineWF`, `EngineExtends`,
  `TermsPrefixStable`, syntactic slice guards, the 53-component `StepOneContract` with automatic
  admissibility `admissible_StepOneContract`, outside-mutual checker specifications, and the
  `CheckDeclPost.toStepDeclReads` bridge to `StepDecl`.
- `Probe.Assembly`: top-of-slice assembly assuming the contracts — `StepOneSteps`,
  `eval_mutual_sound`, `SliceStore.transport`, concrete guard discharge for the five step-one
  payloads, `stepOne_threeRow_assembly` (`P` → `idProp` → `D` on a threaded `Store` and `Terms`),
  `goodTranscript_assembly`, and `badTranscript_assembly`.

## Building

In a Lake workspace containing the normalized `Kernel` image under `generated/`,
`models -> kernel/verification/refinement/models`, `src -> kernel/verification/refinement/src`,
`metalean`, and `probe/` configured as a `[[lean_lib]]` named `Probe`:

```bash
lake build Probe.Mutual Probe.Tactics Probe.Decode Probe.Contracts Probe.Assembly
```
