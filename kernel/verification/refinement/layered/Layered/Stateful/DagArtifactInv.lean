import Layered.Stateful.DagSim
import Layered.Stateful.ModuleArtifactDrawInv
import LeapRefinement.Reader.SessionArtifactCommit
import LeapRefinement.Reader.SessionArtifactLifecycle

/-!
# Single-Step `StepGraphM6` Module Artifact Invariants (`Layered.Stateful.DagArtifactInv`)

Lifts the draw-generic host artifact invariants (`ModuleArtifactDrawInv`) and the Reader module
artifact commit/rollback invariants (`SessionArtifactCommit`, `SessionArtifactLifecycle`) to the
four module-artifact arms of `Layered.Stateful.StepGraphM6`:

- `ModTokenArtifactPremises`: packages the six saved-frame premises on a live input and held
  `ModuleCheckpoint`.
- `stepGraphM6_beginModuleArtifact_artifact_inv`
- `stepGraphM6_commitModuleArtifact_mismatch_refused`
- `stepGraphM6_commitModuleArtifact_artifact_inv`
- `stepGraphM6_rollbackModuleArtifact_mismatch_refused`
- `stepGraphM6_rollbackModuleArtifact_artifact_inv`
- `stepGraphM6_importModuleArtifact_artifact_inv`
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement Leap.Refinement.Fixpoint
open LeapRefinement.Reader
open LeapRefinement.Reader.SessionIndexRollback
open LeapRefinement.Reader.IndexBounds
open LeapRefinement.Reader.IndexRollback

/-! ## Private helpers -/

private theorem rollback_module_artifact_mismatch_eq_dai
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.artifact.ModuleCheckpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hmis : self.transaction ≠ some cp.module.owner)
    (h : Kernel.parse.artifact.Input.rollback_module_artifact self cp = .ok (r, self')) :
    self' = self ∧ ∃ e, r = .Err e := by
  unfold Kernel.parse.artifact.Input.rollback_module_artifact at h
  rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hrb1, h⟩
  unfold Kernel.parse.transaction.Input.rollback at hrb1
  rcases bind_eq_ok hrb1 with ⟨ro, howns, hrb1⟩
  obtain ⟨e, rfl⟩ := parse_transaction_owns_checkpoint_mismatch hmis howns
  rcases Prod.mk.inj (Result.ok_injective hrb1) with ⟨rfl, rfl⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
  exact ⟨rfl, e, rfl⟩

private theorem commit_module_artifact_mismatch_eq_dai
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.artifact.ModuleCheckpoint}
    {module : Kernel.parse.artifact.Module}
    {provenance : Kernel.parse.artifact.manifest.Provenance}
    {r : core.result.Result Kernel.parse.artifact.Section
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hmis : self.transaction ≠ some cp.module.owner)
    (h : Kernel.parse.artifact.io.Input.commit_module_artifact self cp module provenance =
      .ok (r, self')) :
    self' = self ∧ ∃ e, r = .Err e := by
  unfold Kernel.parse.artifact.io.Input.commit_module_artifact at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err e =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, e, rfl⟩
  | Ok _ =>
    unfold Kernel.parse.artifact.Input.commit_hashed_artifact at h
    rcases bind_eq_ok h with ⟨ro, howns, h⟩
    obtain ⟨e, rfl⟩ := parse_transaction_owns_checkpoint_mismatch hmis howns
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, e, rfl⟩

private theorem checkpointWithDraw_ok_tx_eq_dai
    {draw : Option Std.U64} {self self' : Kernel.parse.Input}
    {cp : Kernel.parse.transaction.Checkpoint}
    (h : checkpointWithDraw draw self = .ok (.Ok cp, self')) :
    self'.transaction = some cp.owner := by
  unfold checkpointWithDraw at h
  rcases bind_eq_ok h with ⟨⟨r, self1⟩, _, h⟩
  cases r with
  | Err _ =>
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    exact ((parse_transaction_checkpoint_after_flush_tx h).1 cp rfl).2

private theorem beginModuleArtifactDraw_ok_tx_eq_dai
    {draw₁ draw₂ : Option Std.U64} {self self' : Kernel.parse.Input}
    {module : Kernel.parse.artifact.Module} {rawCp : Kernel.parse.artifact.ModuleCheckpoint}
    (h : beginModuleArtifactDraw draw₁ draw₂ self module = .ok (.Ok rawCp, self')) :
    self'.transaction = some rawCp.module.owner := by
  unfold beginModuleArtifactDraw at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ =>
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    rcases bind_eq_ok h with ⟨r1, _, h⟩
    cases r1 with
    | Err _ =>
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok imports =>
      unfold openModuleArtifactDraw at h
      rcases bind_eq_ok h with ⟨r2, _, h⟩
      cases r2 with
      | Err _ =>
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok _ =>
        rcases bind_eq_ok h with ⟨b, _, h⟩
        cases b with
        | true =>
          simp only [↓reduceIte] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          cases (Prod.mk.inj (Result.ok_injective h)).1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨b1, _, h⟩
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h
            rcases bind_eq_ok h with ⟨_, _, h⟩
            cases (Prod.mk.inj (Result.ok_injective h)).1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            rcases bind_eq_ok h with ⟨b2, _, h⟩
            cases b2 with
            | true =>
              simp only [↓reduceIte] at h
              rcases bind_eq_ok h with ⟨_, _, h⟩
              cases (Prod.mk.inj (Result.ok_injective h)).1
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              rcases bind_eq_ok h with ⟨⟨r3, self1⟩, _, h⟩
              cases r3 with
              | Err _ =>
                cases (Prod.mk.inj (Result.ok_injective h)).1
              | Ok val =>
                rcases bind_eq_ok h with ⟨⟨r4, self2⟩, hcp2, h⟩
                cases r4 with
                | Err _ =>
                  rcases bind_eq_ok h with ⟨⟨r5, _⟩, _, h⟩
                  cases r5 with
                  | Ok _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                | Ok checkpoint =>
                  rcases bind_eq_ok h with ⟨⟨r5, self3⟩, hev, h⟩
                  cases r5 with
                  | Err _ =>
                    rcases bind_eq_ok h with ⟨⟨r6, _⟩, _, h⟩
                    cases r6 with
                    | Ok _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                  | Ok _ =>
                    rcases Prod.mk.inj (Result.ok_injective h) with ⟨hcp, rfl⟩
                    cases hcp
                    have htx2 : self2.transaction = some checkpoint.owner :=
                      checkpointWithDraw_ok_tx_eq_dai hcp2
                    have htx3 : self3.transaction = self2.transaction :=
                      (Layered.Stateful.HeldOwnersDistinctProof.TxFrames.Kernel.parse.views.Input.enter_module_view.kept
                        _ _ _ _ _ _ _ _ hev).2
                    exact htx3.trans htx2

/-! ## Saved-Frame Premises Predicate -/

/-- The six saved-frame premises on a live input `inp` and held module checkpoint `rawCp`
sufficient to apply `commit_module_artifact` or `rollback_module_artifact` preservation
(applicable regardless of `inp.transaction`):
1. `SessionArtifactInv inp` holds with two identical top frames at `rawCp.publication.names.val`
   and duplicated saved index-map snapshots `(savedLen*, savedMap*)`;
2. `rawCp.module.names.val = rawCp.publication.names.val`;
3. `0 < rawCp.publication.names.val`;
4. `rawCp.publication.names.val ≤ sessionArenaLen inp.env.names`;
5. `OptionCompactNameInternWF inp.env.compact_name_intern rawCp.publication.names.val`;
6. Every entry in `savedMapN` is strictly below `rawCp.publication.names.val`. -/
def ModTokenArtifactPremises
    (inp : Kernel.parse.Input)
    (rawCp : Kernel.parse.artifact.ModuleCheckpoint)
    (bs niBs : List Nat)
    (snapsN snapsL snapsE : List (Nat × (Kernel.ingest.Index → Option Std.U32)))
    (savedLenN savedLenL savedLenE : Nat)
    (savedMapN savedMapL savedMapE : Kernel.ingest.Index → Option Std.U32) : Prop :=
  SessionArtifactInv inp
    (bs ++ [rawCp.publication.names.val, rawCp.publication.names.val])
    (niBs ++ [rawCp.publication.names.val, rawCp.publication.names.val])
    ⟨snapsN ++ [(savedLenN, savedMapN), (savedLenN, savedMapN)],
     snapsL ++ [(savedLenL, savedMapL), (savedLenL, savedMapL)],
     snapsE ++ [(savedLenE, savedMapE), (savedLenE, savedMapE)]⟩ ∧
  rawCp.module.names.val = rawCp.publication.names.val ∧
  0 < rawCp.publication.names.val ∧
  rawCp.publication.names.val ≤ sessionArenaLen inp.env.names ∧
  OptionCompactNameInternWF inp.env.compact_name_intern rawCp.publication.names.val ∧
  (∀ idx v, savedMapN idx = some v → v.val < rawCp.publication.names.val)

/-! ## Single-Step `StepGraphM6` Theorems -/

/-- Single-step `StepGraphM6` preservation for `.beginModuleArtifact`:
- Uses `pre` (`ev.pre`) after `hostObs.apply st` and threads both `DrawOwner` steps without
  equating draw success with checkpoint success.
- Unconditionally preserves `sessionArenaLen` on both name arenas and `env.written`.
- On `Ok mid`, `mid = pre.nextModToken`, allocates `rawCp` in `post.modTokens`, establishes
  `inp'.transaction = some rawCp.module.owner`, `inp'.clique = inp.clique`,
  `inp'.env.compact_name_intern = none`, and all six saved-frame premises in
  `ModTokenArtifactPremises inp' rawCp`.
- On `Err e`, allocates no module token and leaves `0`, `1` (`compact_name_intern = none`), or
  `2` (`compact_name_intern = none`) frames on `inp'`. -/
theorem stepGraphM6_beginModuleArtifact_artifact_inv (w64 : System.Platform.numBits = 64)
    {st pre post : MultiProcess.HostState} {hostObs : MultiProcess.HostObs}
    {iid : InputId} {arg : MultiProcess.AbiModuleArg}
    {ret : MultiProcess.CallReturn (.beginModuleArtifact iid arg)}
    {inp : Kernel.parse.Input}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hstep : StepGraphM6 st ⟨.beginModuleArtifact iid arg, pre, ret, post, hostObs⟩)
    (hinp : pre.inputs iid = some inp)
    (hinv : SessionArtifactInv inp bs niBs snaps) :
    ∃ (inp' : Kernel.parse.Input) (draw₁ draw₂ : Option Std.U64) (midOwner nextOwner' : Std.U64),
      DrawOwner pre.nextOwner draw₁ midOwner ∧
      DrawOwner midOwner draw₂ nextOwner' ∧
      sessionArenaLen inp'.env.names = sessionArenaLen inp.env.names ∧
      sessionArenaLen inp'.env.name_keys = sessionArenaLen inp.env.name_keys ∧
      inp'.env.written = inp.env.written ∧
      (∀ mid, ret = .Ok mid →
        mid = pre.nextModToken ∧
        ∃ rawCp,
          post = { (pre.updateInput iid inp').allocModToken rawCp with nextOwner := nextOwner' } ∧
          inp'.transaction = some rawCp.module.owner ∧
          rawCp.publication.names.val = sessionArenaLen inp.env.names ∧
          inp'.clique = inp.clique ∧
          inp'.env.compact_name_intern = none ∧
          ModTokenArtifactPremises inp' rawCp bs niBs
            snaps.names snaps.levels snaps.exprs
            (L inp.names) (L inp.levels) (L inp.exprs)
            (logicalGet inp.names) (logicalGet inp.levels) (logicalGet inp.exprs)) ∧
      (∀ e, ret = .Err e →
        post = { pre.updateInput iid inp' with nextOwner := nextOwner' } ∧
        (SessionArtifactInv inp' bs niBs snaps ∨
         (inp'.env.compact_name_intern = none ∧
          SessionArtifactInv inp'
            (bs ++ [sessionArenaLen inp.env.names])
            (niBs ++ [sessionArenaLen inp.env.names])
            ⟨snaps.names ++ [(L inp.names, logicalGet inp.names)],
             snaps.levels ++ [(L inp.levels, logicalGet inp.levels)],
             snaps.exprs ++ [(L inp.exprs, logicalGet inp.exprs)]⟩) ∨
         (inp'.env.compact_name_intern = none ∧
          SessionArtifactInv inp'
            (bs ++ [sessionArenaLen inp.env.names, sessionArenaLen inp.env.names])
            (niBs ++ [sessionArenaLen inp.env.names, sessionArenaLen inp.env.names])
            ⟨snaps.names ++ [(L inp.names, logicalGet inp.names),
                             (L inp.names, logicalGet inp.names)],
             snaps.levels ++ [(L inp.levels, logicalGet inp.levels),
                              (L inp.levels, logicalGet inp.levels)],
             snaps.exprs ++ [(L inp.exprs, logicalGet inp.exprs),
                             (L inp.exprs, logicalGet inp.exprs)]⟩))) := by
  rcases hstep with ⟨_, inp0, inp', rawArg, draw₁, draw₂, midOwner, nextOwner', rawRet,
    hinp0, _, hd₁, hd₂, hbm, hmatch⟩
  have hEq : inp0 = inp := Option.some.inj (hinp0.symm.trans hinp)
  subst inp0
  obtain ⟨hlenN, hlenK, hwr, hok, herr⟩ := beginModuleArtifactDraw_artifact_inv w64 hinv hbm
  refine ⟨inp', draw₁, draw₂, midOwner, nextOwner', hd₁, hd₂, hlenN, hlenK, hwr, ?_, ?_⟩
  · intro mid hmid
    cases rawRet with
    | Err _ =>
      rcases hmatch with ⟨hret, _⟩
      rw [hret] at hmid
      cases hmid
    | Ok rawCp =>
      rcases hmatch with ⟨hret, hpost⟩
      rw [hret] at hmid
      cases hmid
      obtain ⟨hpubN, hmodN, hpos, hclq, hcni, hinv', hbound⟩ := hok rawCp rfl
      have hmodEq : rawCp.module.names.val = rawCp.publication.names.val := hmodN.trans hpubN.symm
      have htx' : inp'.transaction = some rawCp.module.owner :=
        beginModuleArtifactDraw_ok_tx_eq_dai hbm
      have hle : rawCp.publication.names.val ≤ sessionArenaLen inp'.env.names :=
        Nat.le_of_eq (hpubN.trans hlenN.symm)
      have hcniWF : OptionCompactNameInternWF inp'.env.compact_name_intern
          rawCp.publication.names.val := by
        rw [hcni]
        trivial
      have hinv'' : SessionArtifactInv inp'
          (bs ++ [rawCp.publication.names.val, rawCp.publication.names.val])
          (niBs ++ [rawCp.publication.names.val, rawCp.publication.names.val])
          ⟨snaps.names ++ [(L inp.names, logicalGet inp.names),
                           (L inp.names, logicalGet inp.names)],
           snaps.levels ++ [(L inp.levels, logicalGet inp.levels),
                            (L inp.levels, logicalGet inp.levels)],
           snaps.exprs ++ [(L inp.exprs, logicalGet inp.exprs),
                           (L inp.exprs, logicalGet inp.exprs)]⟩ := by
        simpa only [hmodEq] using hinv'
      exact ⟨rfl, rawCp, hpost, htx', hpubN, hclq, hcni,
        ⟨hinv'', hmodEq, hpos, hle, hcniWF, hbound⟩⟩
  · intro e he
    cases rawRet with
    | Ok _ =>
      rcases hmatch with ⟨hret, _⟩
      rw [hret] at he
      cases he
    | Err e0 =>
      rcases hmatch with ⟨_, hpost⟩
      exact ⟨hpost, herr e0 rfl⟩

/-- Single-step `StepGraphM6` frame-free owner-mismatch refusal for `.commitModuleArtifact`:
when `inp.transaction ≠ some rawCp.module.owner`, the call refuses with `.Err e`, leaves `inp`
unchanged, and drops `cp` from `modTokens` (`post = (pre.updateInput iid inp).dropModToken cp`),
requiring no saved-frame premises or `w64`. -/
theorem stepGraphM6_commitModuleArtifact_mismatch_refused
    {st pre post : MultiProcess.HostState} {hostObs : MultiProcess.HostObs}
    {iid : InputId} {cp : MultiProcess.ModuleTokenId}
    {arg : MultiProcess.AbiModuleArg} {prov : Model.Provenance}
    {ret : MultiProcess.CallReturn (.commitModuleArtifact iid cp arg prov)}
    {inp : Kernel.parse.Input} {rawCp : Kernel.parse.artifact.ModuleCheckpoint}
    (hstep : StepGraphM6 st ⟨.commitModuleArtifact iid cp arg prov, pre, ret, post, hostObs⟩)
    (hinp : pre.inputs iid = some inp)
    (htok : pre.modTokens cp = some rawCp)
    (hmis : inp.transaction ≠ some rawCp.module.owner) :
    post = (pre.updateInput iid inp).dropModToken cp ∧
    ∃ e, ret = .Err e := by
  rcases hstep with ⟨_, inp0, inp', rawCp0, rawArg, rawRet,
    hinp0, htok0, _, hc, hpost, hmatch⟩
  have hInpEq : inp0 = inp := Option.some.inj (hinp0.symm.trans hinp)
  have hCpEq : rawCp0 = rawCp := Option.some.inj (htok0.symm.trans htok)
  subst inp0
  subst rawCp0
  obtain ⟨rfl, e, rfl⟩ := commit_module_artifact_mismatch_eq_dai hmis hc
  exact ⟨hpost, e, hmatch⟩

/-- Single-step `StepGraphM6` preservation for `.commitModuleArtifact` given the six saved-frame
premises (`ModTokenArtifactPremises`), applicable regardless of `inp.transaction`:
- Always drops `cp` from `modTokens` (`post = (pre.updateInput iid inp').dropModToken cp`).
- Unconditionally preserves `env.written` and `env.compact_name_intern`.
- Pops both frames on `Ok` (preserving arena lengths, `clique`, and index maps), and leaves `0`
  (rewound), `1` (rewound or unrewound), or `2` (unrewound with `IndexMapsEq`) frames on `Err`. -/
theorem stepGraphM6_commitModuleArtifact_artifact_inv (w64 : System.Platform.numBits = 64)
    {st pre post : MultiProcess.HostState} {hostObs : MultiProcess.HostObs}
    {iid : InputId} {cp : MultiProcess.ModuleTokenId}
    {arg : MultiProcess.AbiModuleArg} {prov : Model.Provenance}
    {ret : MultiProcess.CallReturn (.commitModuleArtifact iid cp arg prov)}
    {inp : Kernel.parse.Input} {rawCp : Kernel.parse.artifact.ModuleCheckpoint}
    {bs niBs : List Nat}
    {snapsN snapsL snapsE : List (Nat × (Kernel.ingest.Index → Option Std.U32))}
    {savedLenN savedLenL savedLenE : Nat}
    {savedMapN savedMapL savedMapE : Kernel.ingest.Index → Option Std.U32}
    (hstep : StepGraphM6 st ⟨.commitModuleArtifact iid cp arg prov, pre, ret, post, hostObs⟩)
    (hinp : pre.inputs iid = some inp)
    (htok : pre.modTokens cp = some rawCp)
    (hprem : ModTokenArtifactPremises inp rawCp bs niBs snapsN snapsL snapsE
      savedLenN savedLenL savedLenE savedMapN savedMapL savedMapE) :
    ∃ inp' : Kernel.parse.Input,
      post = (pre.updateInput iid inp').dropModToken cp ∧
      inp'.env.written = inp.env.written ∧
      inp'.env.compact_name_intern = inp.env.compact_name_intern ∧
      (∀ out, ret = .Ok out →
        SessionArtifactInv inp' bs niBs ⟨snapsN, snapsL, snapsE⟩ ∧
        sessionArenaLen inp'.env.names = sessionArenaLen inp.env.names ∧
        sessionArenaLen inp'.env.name_keys = sessionArenaLen inp.env.name_keys ∧
        inp'.clique = inp.clique ∧
        L inp'.names = L inp.names ∧ logicalGet inp'.names = logicalGet inp.names ∧
        L inp'.levels = L inp.levels ∧ logicalGet inp'.levels = logicalGet inp.levels ∧
        L inp'.exprs = L inp.exprs ∧ logicalGet inp'.exprs = logicalGet inp.exprs) ∧
      (∀ e, ret = .Err e →
        (SessionArtifactInv inp' bs niBs ⟨snapsN, snapsL, snapsE⟩ ∧
         sessionArenaLen inp'.env.names = rawCp.publication.names.val ∧
         inp'.clique = none ∧
         L inp'.names = savedLenN ∧ logicalGet inp'.names = savedMapN ∧
         L inp'.levels = savedLenL ∧ logicalGet inp'.levels = savedMapL ∧
         L inp'.exprs = savedLenE ∧ logicalGet inp'.exprs = savedMapE) ∨
        (SessionArtifactInv inp'
           (bs ++ [rawCp.publication.names.val])
           (niBs ++ [rawCp.publication.names.val])
           ⟨snapsN ++ [(savedLenN, savedMapN)],
            snapsL ++ [(savedLenL, savedMapL)],
            snapsE ++ [(savedLenE, savedMapE)]⟩ ∧
         ((sessionArenaLen inp'.env.names = rawCp.publication.names.val ∧
           inp'.clique = none ∧
           L inp'.names = savedLenN ∧ logicalGet inp'.names = savedMapN ∧
           L inp'.levels = savedLenL ∧ logicalGet inp'.levels = savedMapL ∧
           L inp'.exprs = savedLenE ∧ logicalGet inp'.exprs = savedMapE) ∨
          (sessionArenaLen inp'.env.names = sessionArenaLen inp.env.names ∧
           inp'.clique = inp.clique ∧
           L inp'.names = L inp.names ∧ logicalGet inp'.names = logicalGet inp.names ∧
           L inp'.levels = L inp.levels ∧ logicalGet inp'.levels = logicalGet inp.levels ∧
           L inp'.exprs = L inp.exprs ∧ logicalGet inp'.exprs = logicalGet inp.exprs))) ∨
        (SessionArtifactInv inp'
           (bs ++ [rawCp.publication.names.val, rawCp.publication.names.val])
           (niBs ++ [rawCp.publication.names.val, rawCp.publication.names.val])
           ⟨snapsN ++ [(savedLenN, savedMapN), (savedLenN, savedMapN)],
            snapsL ++ [(savedLenL, savedMapL), (savedLenL, savedMapL)],
            snapsE ++ [(savedLenE, savedMapE), (savedLenE, savedMapE)]⟩ ∧
         sessionArenaLen inp'.env.names = sessionArenaLen inp.env.names ∧
         inp'.clique = inp.clique ∧
         IndexMapsEq inp inp')) := by
  rcases hstep with ⟨_, inp0, inp', rawCp0, rawArg, rawRet,
    hinp0, htok0, _, hc, hpost, hmatch⟩
  have hInpEq : inp0 = inp := Option.some.inj (hinp0.symm.trans hinp)
  have hCpEq : rawCp0 = rawCp := Option.some.inj (htok0.symm.trans htok)
  subst inp0
  subst rawCp0
  rcases hprem with ⟨hinv, hmodEq, hpos, hle, hcni, hbound⟩
  obtain ⟨hwr, hcni', hok, herr⟩ :=
    parse_artifact_io_commit_module_artifact_inv w64 hinv hmodEq hpos hle hcni hbound hc
  refine ⟨inp', hpost, hwr, hcni', ?_, ?_⟩
  · intro out hout
    cases rawRet with
    | Err _ =>
      rw [hmatch] at hout
      cases hout
    | Ok sec =>
      exact hok sec rfl
  · intro e he
    cases rawRet with
    | Ok _ =>
      rw [hmatch] at he
      cases he
    | Err e0 =>
      exact herr e0 rfl

/-- Single-step `StepGraphM6` frame-free owner-mismatch refusal for `.rollbackModuleArtifact`:
when `inp.transaction ≠ some rawCp.module.owner`, the call refuses with `.Err e`, leaves `inp`
unchanged, and drops `cp` from `modTokens` (`post = (pre.updateInput iid inp).dropModToken cp`),
requiring no saved-frame premises or `w64`. -/
theorem stepGraphM6_rollbackModuleArtifact_mismatch_refused
    {st pre post : MultiProcess.HostState} {hostObs : MultiProcess.HostObs}
    {iid : InputId} {cp : MultiProcess.ModuleTokenId}
    {ret : MultiProcess.CallReturn (.rollbackModuleArtifact iid cp)}
    {inp : Kernel.parse.Input} {rawCp : Kernel.parse.artifact.ModuleCheckpoint}
    (hstep : StepGraphM6 st ⟨.rollbackModuleArtifact iid cp, pre, ret, post, hostObs⟩)
    (hinp : pre.inputs iid = some inp)
    (htok : pre.modTokens cp = some rawCp)
    (hmis : inp.transaction ≠ some rawCp.module.owner) :
    post = (pre.updateInput iid inp).dropModToken cp ∧
    ∃ e, ret = .Err e := by
  rcases hstep with ⟨_, inp0, inp', rawCp0, hinp0, htok0, hrb, hpost⟩
  have hInpEq : inp0 = inp := Option.some.inj (hinp0.symm.trans hinp)
  have hCpEq : rawCp0 = rawCp := Option.some.inj (htok0.symm.trans htok)
  subst inp0
  subst rawCp0
  obtain ⟨rfl, e, hr⟩ := rollback_module_artifact_mismatch_eq_dai hmis hrb
  exact ⟨hpost, e, hr⟩

/-- Single-step `StepGraphM6` preservation for `.rollbackModuleArtifact` given the six saved-frame
premises (`ModTokenArtifactPremises`), applicable regardless of `inp.transaction`:
- Always drops `cp` from `modTokens` (`post = (pre.updateInput iid inp').dropModToken cp`).
- Unconditionally preserves `env.written` and `env.compact_name_intern`.
- Pops both frames and rewinds to `rawCp.publication.names.val` on `Ok ()`, and either leaves
  `inp' = inp` (2 frames retained) or pops only the module frame and rewinds to
  `rawCp.publication.names.val` (1 frame retained) on `Err`. -/
theorem stepGraphM6_rollbackModuleArtifact_artifact_inv (w64 : System.Platform.numBits = 64)
    {st pre post : MultiProcess.HostState} {hostObs : MultiProcess.HostObs}
    {iid : InputId} {cp : MultiProcess.ModuleTokenId}
    {ret : MultiProcess.CallReturn (.rollbackModuleArtifact iid cp)}
    {inp : Kernel.parse.Input} {rawCp : Kernel.parse.artifact.ModuleCheckpoint}
    {bs niBs : List Nat}
    {snapsN snapsL snapsE : List (Nat × (Kernel.ingest.Index → Option Std.U32))}
    {savedLenN savedLenL savedLenE : Nat}
    {savedMapN savedMapL savedMapE : Kernel.ingest.Index → Option Std.U32}
    (hstep : StepGraphM6 st ⟨.rollbackModuleArtifact iid cp, pre, ret, post, hostObs⟩)
    (hinp : pre.inputs iid = some inp)
    (htok : pre.modTokens cp = some rawCp)
    (hprem : ModTokenArtifactPremises inp rawCp bs niBs snapsN snapsL snapsE
      savedLenN savedLenL savedLenE savedMapN savedMapL savedMapE) :
    ∃ inp' : Kernel.parse.Input,
      post = (pre.updateInput iid inp').dropModToken cp ∧
      inp'.env.written = inp.env.written ∧
      inp'.env.compact_name_intern = inp.env.compact_name_intern ∧
      (ret = .Ok () →
        SessionArtifactInv inp' bs niBs ⟨snapsN, snapsL, snapsE⟩ ∧
        sessionArenaLen inp'.env.names = rawCp.publication.names.val ∧
        inp'.clique = none ∧
        L inp'.names = savedLenN ∧ logicalGet inp'.names = savedMapN ∧
        L inp'.levels = savedLenL ∧ logicalGet inp'.levels = savedMapL ∧
        L inp'.exprs = savedLenE ∧ logicalGet inp'.exprs = savedMapE) ∧
      (∀ e, ret = .Err e →
        inp' = inp ∨
        (SessionArtifactInv inp'
           (bs ++ [rawCp.publication.names.val])
           (niBs ++ [rawCp.publication.names.val])
           ⟨snapsN ++ [(savedLenN, savedMapN)],
            snapsL ++ [(savedLenL, savedMapL)],
            snapsE ++ [(savedLenE, savedMapE)]⟩ ∧
         sessionArenaLen inp'.env.names = rawCp.publication.names.val ∧
         inp'.clique = none ∧
         L inp'.names = savedLenN ∧ logicalGet inp'.names = savedMapN ∧
         L inp'.levels = savedLenL ∧ logicalGet inp'.levels = savedMapL ∧
         L inp'.exprs = savedLenE ∧ logicalGet inp'.exprs = savedMapE)) := by
  rcases hstep with ⟨_, inp0, inp', rawCp0, hinp0, htok0, hrb, hpost⟩
  have hInpEq : inp0 = inp := Option.some.inj (hinp0.symm.trans hinp)
  have hCpEq : rawCp0 = rawCp := Option.some.inj (htok0.symm.trans htok)
  subst inp0
  subst rawCp0
  rcases hprem with ⟨hinv, hmodEq, hpos, hle, hcni, hbound⟩
  have hinv_m : SessionArtifactInv inp
      (bs ++ [rawCp.publication.names.val, rawCp.module.names.val])
      (niBs ++ [rawCp.publication.names.val, rawCp.module.names.val])
      ⟨snapsN ++ [(savedLenN, savedMapN), (savedLenN, savedMapN)],
       snapsL ++ [(savedLenL, savedMapL), (savedLenL, savedMapL)],
       snapsE ++ [(savedLenE, savedMapE), (savedLenE, savedMapE)]⟩ := by
    simpa only [hmodEq] using hinv
  obtain ⟨hwr, hcni', hok, herr⟩ :=
    parse_artifact_rollback_module_artifact_inv w64 hinv_m hpos (Nat.le_of_eq hmodEq.symm)
      (by rw [hmodEq]; exact hle) hcni hbound (by rw [hmodEq]; exact hbound) hrb
  refine ⟨inp', hpost, hwr, hcni', hok, fun e he => ?_⟩
  rcases herr e he with hself | h1
  · exact Or.inl hself
  · rcases h1 with ⟨hinv1, hlen1, hclq1, hLN1, hlogN1, hLL1, hlogL1, hLE1, hlogE1⟩
    exact Or.inr ⟨hinv1, hlen1.trans hmodEq, hclq1, hLN1, hlogN1, hLL1, hlogL1, hLE1, hlogE1⟩

/-- Single-step `StepGraphM6` preservation for `.importModuleArtifact`:
- Uses `pre` (`ev.pre`) after `hostObs.apply st`, threads both `DrawOwner` steps without equating
  draw success with checkpoint success, and updates only `inputs iid` and `nextOwner`.
- Unconditionally preserves `env.written = none` and weak `sessionArenaLen` growth.
- On `Ok prov`, restores `SessionArtifactInv inp' bs niBs snaps`, preserves `clique`, and sets
  `env.compact_name_intern = none`.
- On `Err e`, leaves `0` frames (with `sessionArenaLen` unchanged), `1` frame
  (`compact_name_intern = none`), or `2` frames (`compact_name_intern = none`). -/
theorem stepGraphM6_importModuleArtifact_artifact_inv (w64 : System.Platform.numBits = 64)
    {st pre post : MultiProcess.HostState} {hostObs : MultiProcess.HostObs}
    {iid : InputId} {arg : MultiProcess.AbiModuleArg}
    {bytes : List UInt8} {hash : Model.Digest}
    {ret : MultiProcess.CallReturn (.importModuleArtifact iid arg bytes hash)}
    {inp : Kernel.parse.Input}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hstep : StepGraphM6 st ⟨.importModuleArtifact iid arg bytes hash, pre, ret, post, hostObs⟩)
    (hinp : pre.inputs iid = some inp)
    (hinv : SessionArtifactInv inp bs niBs snaps) :
    ∃ (inp' : Kernel.parse.Input) (draw₁ draw₂ : Option Std.U64) (midOwner nextOwner' : Std.U64),
      DrawOwner pre.nextOwner draw₁ midOwner ∧
      DrawOwner midOwner draw₂ nextOwner' ∧
      post = { pre.updateInput iid inp' with nextOwner := nextOwner' } ∧
      (inp.env.written = none → inp'.env.written = none) ∧
      sessionArenaLen inp.env.names ≤ sessionArenaLen inp'.env.names ∧
      (∀ prov, ret = .Ok prov →
        SessionArtifactInv inp' bs niBs snaps ∧
        inp'.clique = inp.clique ∧
        inp'.env.compact_name_intern = none) ∧
      (∀ e, ret = .Err e →
        (SessionArtifactInv inp' bs niBs snaps ∧
         sessionArenaLen inp'.env.names = sessionArenaLen inp.env.names) ∨
        (inp'.env.compact_name_intern = none ∧
         SessionArtifactInv inp'
           (bs ++ [sessionArenaLen inp.env.names])
           (niBs ++ [sessionArenaLen inp.env.names])
           ⟨snaps.names ++ [(L inp.names, logicalGet inp.names)],
            snaps.levels ++ [(L inp.levels, logicalGet inp.levels)],
            snaps.exprs ++ [(L inp.exprs, logicalGet inp.exprs)]⟩) ∨
        (inp'.env.compact_name_intern = none ∧
         SessionArtifactInv inp'
           (bs ++ [sessionArenaLen inp.env.names, sessionArenaLen inp.env.names])
           (niBs ++ [sessionArenaLen inp.env.names, sessionArenaLen inp.env.names])
           ⟨snaps.names ++ [(L inp.names, logicalGet inp.names),
                            (L inp.names, logicalGet inp.names)],
            snaps.levels ++ [(L inp.levels, logicalGet inp.levels),
                             (L inp.levels, logicalGet inp.levels)],
            snaps.exprs ++ [(L inp.exprs, logicalGet inp.exprs),
                            (L inp.exprs, logicalGet inp.exprs)]⟩)) := by
  rcases hstep with ⟨_, inp0, inp', rawArg, hb, draw₁, draw₂, midOwner, nextOwner', rawRet,
    hinp0, _, hd₁, hd₂, himp, hpost, hmatch⟩
  have hEq : inp0 = inp := Option.some.inj (hinp0.symm.trans hinp)
  subst inp0
  obtain ⟨hwr, hle, hok, herr⟩ := importModuleArtifactDraw_artifact_inv w64 hinv himp
  refine ⟨inp', draw₁, draw₂, midOwner, nextOwner', hd₁, hd₂, hpost, hwr, hle, ?_, ?_⟩
  · intro prov hprov
    cases rawRet with
    | Err _ =>
      rw [hmatch] at hprov
      cases hprov
    | Ok p =>
      exact hok p rfl
  · intro e he
    cases rawRet with
    | Ok _ =>
      rw [hmatch] at he
      cases he
    | Err e0 =>
      exact herr e0 rfl

end Layered.Stateful
