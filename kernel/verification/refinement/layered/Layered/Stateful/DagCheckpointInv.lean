import Layered.Stateful.DagSim
import LeapRefinement.Reader.SessionArtifactLifecycle

/-!
# Single-Step `StepGraphM6` Nested Session Checkpoint Invariants

Proves single-step `SessionArtifactInv` preservation and owner-mismatch refusal for the three
ordinary session checkpoint calls in `StepSessionM6` (`DagSim.lean:122–151`):

- `stepGraphM6_checkpoint_artifact_inv`: covers both `flush = Err` and `flush = Ok ()` +
  `checkpoint_after_flush` with arbitrary `drawAns`, recording `cp.parent = inp.transaction`,
  `inp'.transaction = some cp.owner`, `inp'.env.compact_name_intern = none`, and the pushed
  checkpoint frame on `Ok`.
- `stepGraphM6_commitCheckpoint_mismatch_refused` and `stepGraphM6_commitCheckpoint_artifact_inv`:
  preserve token retention (`post = pre.updateInput iid inp'`) with zero rollback premises.
- `stepGraphM6_rollbackCheckpoint_mismatch_refused` and
  `stepGraphM6_rollbackCheckpoint_artifact_inv`: preserve token drop
  (`post = (pre.updateInput iid inp').dropToken tid`) and owner-forced `Ok ()` rollback.
-/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.Statement Leap.Refinement.Fixpoint
open LeapRefinement.Reader
open LeapRefinement.Reader.SessionIndexRollback
open LeapRefinement.Reader.IndexBounds
open LeapRefinement.Reader.IndexRollback

private theorem commit_checkpoint_err_tx_dci
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.transaction.Input.commit_checkpoint self cp = .ok (r, self'))
    {e : Kernel.error_ast.Error Kernel.error.Diagnostic} (herr : r = .Err e) :
    self'.transaction = self.transaction := by
  unfold Kernel.parse.transaction.Input.commit_checkpoint at h
  rcases bind_eq_ok h with ⟨ro, _, h⟩
  cases ro with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    rfl
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨self0, _⟩, hho, h⟩
    have hself0 : self0 = self := by
      split at hho <;> exact (Prod.mk.inj (Result.ok_injective hho)).1.symm
    subst self0
    rcases bind_eq_ok h with ⟨s, hs, h⟩
    cases s with
    | inr p =>
      have hp2 : p.2 = self' := congrArg Prod.snd (Result.ok_injective h)
      have hp2_self : p.2 = self := by
        split at hs
        · rcases bind_eq_ok hs with ⟨_, _, hs⟩
          split at hs
          · rcases bind_eq_ok hs with ⟨_, _, hs⟩
            cases Sum.inr.inj (Result.ok_injective hs); rfl
          · cases Result.ok_injective hs
        · cases Result.ok_injective hs
      rw [← hp2, hp2_self]
    | inl _ =>
      rcases bind_eq_ok h with ⟨⟨r1, self2⟩, hfl, h⟩
      cases r1 with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact (HeldOwnersDistinctProof.TxFrames.Kernel.parse.Input.flush.kept self _ hfl).2
      | Ok _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        dsimp only at h
        split at h
        · rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨hr, -⟩
          rw [← hr] at herr
          cases herr
        · rcases Prod.mk.inj (Result.ok_injective h) with ⟨hr, -⟩
          rw [← hr] at herr
          cases herr

/-- Single-step `StepGraphM6` preservation for `.session (.checkpoint iid)`:
- Uses `pre` (`ev.pre`) after `hostObs.apply st` and covers both `flush = Err` (no `DrawOwner`,
  `nextOwner` unchanged) and `flush = Ok ()` + `checkpoint_after_flush` with arbitrary `drawAns`
  (including `drawAns = none`), making no claim of strict owner advance from the existential
  `DrawOwner` witness alone.
- Unconditionally preserves `sessionArenaLen` on both name arenas, `clique`, `env.written`, and
  `L`/`logicalGet` on all three index maps.
- On `Ok tid`, `tid = (pre.nextTokenEvent, 0)`, allocates `cp` in `post.tokens`, records
  `cp.parent = inp.transaction`, `inp'.transaction = some cp.owner`,
  `inp'.env.compact_name_intern = none`, `cp.names.val = sessionArenaLen inp.env.names`,
  `0 < cp.names.val`, pushed `SessionArtifactInv`, and the saved `names` handle bound.
- On `Err e`, allocates no token, preserves `inp'.transaction = inp.transaction`,
  `inp'.env.compact_name_intern = inp.env.compact_name_intern`, and
  `SessionArtifactInv inp' bs niBs snaps`. -/
theorem stepGraphM6_checkpoint_artifact_inv (w64 : System.Platform.numBits = 64)
    {st pre post : MultiProcess.HostState} {hostObs : MultiProcess.HostObs}
    {iid : InputId}
    {ret : MultiProcess.CallReturn (.session (.checkpoint iid))}
    {inp : Kernel.parse.Input}
    {bs niBs : List Nat} {snaps : SessionIndexSnaps}
    (hstep : StepGraphM6 st ⟨.session (.checkpoint iid), pre, ret, post, hostObs⟩)
    (hinp : pre.inputs iid = some inp)
    (hinv : SessionArtifactInv inp bs niBs snaps) :
    ∃ inp' : Kernel.parse.Input,
      sessionArenaLen inp'.env.names = sessionArenaLen inp.env.names ∧
      sessionArenaLen inp'.env.name_keys = sessionArenaLen inp.env.name_keys ∧
      inp'.clique = inp.clique ∧
      inp'.env.written = inp.env.written ∧
      L inp'.names = L inp.names ∧ logicalGet inp'.names = logicalGet inp.names ∧
      L inp'.levels = L inp.levels ∧ logicalGet inp'.levels = logicalGet inp.levels ∧
      L inp'.exprs = L inp.exprs ∧ logicalGet inp'.exprs = logicalGet inp.exprs ∧
      (∀ tid, ret = .Ok tid →
        tid = (pre.nextTokenEvent, 0) ∧
        ∃ (cp : Kernel.parse.transaction.Checkpoint) (drawAns : Option Std.U64)
          (nextOwner' : Std.U64),
          DrawOwner pre.nextOwner drawAns nextOwner' ∧
          post = { (pre.updateInput iid inp').allocToken cp with nextOwner := nextOwner' } ∧
          cp.parent = inp.transaction ∧
          inp'.transaction = some cp.owner ∧
          cp.names.val = sessionArenaLen inp.env.names ∧
          0 < cp.names.val ∧
          inp'.env.compact_name_intern = none ∧
          SessionArtifactInv inp' (bs ++ [cp.names.val]) (niBs ++ [cp.names.val])
            ⟨snaps.names ++ [(L inp.names, logicalGet inp.names)],
             snaps.levels ++ [(L inp.levels, logicalGet inp.levels)],
             snaps.exprs ++ [(L inp.exprs, logicalGet inp.exprs)]⟩ ∧
          ∀ idx v, logicalGet inp.names idx = some v → v.val < cp.names.val) ∧
      (∀ e, ret = .Err e →
        (post = pre.updateInput iid inp' ∨
         ∃ (drawAns : Option Std.U64) (nextOwner' : Std.U64),
           DrawOwner pre.nextOwner drawAns nextOwner' ∧
           post = { pre.updateInput iid inp' with nextOwner := nextOwner' }) ∧
        inp'.transaction = inp.transaction ∧
        inp'.env.compact_name_intern = inp.env.compact_name_intern ∧
        SessionArtifactInv inp' bs niBs snaps) := by
  obtain ⟨inp0, inp1, flushRet, hinp0, hfl, hrest⟩ := hstep.2
  rw [hinp] at hinp0
  cases Option.some.inj hinp0
  have htx1 : inp1.transaction = inp.transaction :=
    (HeldOwnersDistinctProof.TxFrames.Kernel.parse.Input.flush.kept inp _ hfl).2
  cases flushRet with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := hrest
    obtain ⟨hlenN, hlenK, hclq, hwr, hLN, hlogN, hLL, hlogL, hLE, hlogE, _, hcpErr⟩ :=
      parse_transaction_flush_checkpoint_artifact_inv w64 (r := .Err e) hinv hfl
        (fun _ he => by cases he; exact ⟨rfl, rfl⟩)
        (fun h => by cases h)
    obtain ⟨hcni', hinv'⟩ := hcpErr e rfl
    exact ⟨inp1, hlenN, hlenK, hclq, hwr, hLN, hlogN, hLL, hlogL, hLE, hlogE,
      (fun _ hok => by cases hok),
      fun _ _ => ⟨Or.inl rfl, htx1, hcni', hinv'⟩⟩
  | Ok u =>
    cases u
    obtain ⟨drawAns, nextOwner', inp', rawRet, hdraw, hcaf, hmatch⟩ := hrest
    obtain ⟨hlenN, hlenK, hclq, hwr, hLN, hlogN, hLL, hlogL, hLE, hlogE, hcpOk, hcpErr⟩ :=
      parse_transaction_flush_checkpoint_artifact_inv w64 hinv hfl
        (fun _ h => by cases h)
        (fun _ => ⟨drawAns, hcaf⟩)
    obtain ⟨htxOk, htxErr⟩ := parse_transaction_checkpoint_after_flush_tx hcaf
    cases rawRet with
    | Ok cp =>
      obtain ⟨rfl, rfl⟩ := hmatch
      obtain ⟨hpar, htx'⟩ := htxOk cp rfl
      obtain ⟨hcpLen, hcpPos, hcni', hinv', hbound⟩ := hcpOk cp rfl
      refine ⟨inp', hlenN, hlenK, hclq, hwr, hLN, hlogN, hLL, hlogL, hLE, hlogE,
        ?_, fun _ herr => by cases herr⟩
      intro tid htid
      cases core.result.Result.Ok.inj htid
      exact ⟨rfl, cp, drawAns, nextOwner', hdraw, rfl, hpar.trans htx1, htx',
        hcpLen, hcpPos, hcni', hinv', hbound⟩
    | Err e =>
      obtain ⟨rfl, rfl⟩ := hmatch
      have htx' : inp'.transaction = inp.transaction := (htxErr e rfl).trans htx1
      obtain ⟨hcni', hinv'⟩ := hcpErr e rfl
      exact ⟨inp', hlenN, hlenK, hclq, hwr, hLN, hlogN, hLL, hlogL, hLE, hlogE,
        (fun _ hok => by cases hok),
        fun _ _ => ⟨Or.inr ⟨drawAns, nextOwner', hdraw, rfl⟩, htx', hcni', hinv'⟩⟩

/-- Single-step `StepGraphM6` owner-mismatch refusal for `.session (.commitCheckpoint iid tid)`:
when `inp.transaction ≠ some cp.owner`, the call refuses with `.Err e`, leaves `inp` unchanged,
and retains `tid` in `post.tokens` (`post = pre.updateInput iid inp`). -/
theorem stepGraphM6_commitCheckpoint_mismatch_refused
    {st pre post : MultiProcess.HostState} {hostObs : MultiProcess.HostObs}
    {iid : InputId} {tid : TokenId}
    {ret : MultiProcess.CallReturn (.session (.commitCheckpoint iid tid))}
    {inp : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    (hstep : StepGraphM6 st ⟨.session (.commitCheckpoint iid tid), pre, ret, post, hostObs⟩)
    (hinp : pre.inputs iid = some inp)
    (htok : pre.tokens tid = some cp)
    (hmis : inp.transaction ≠ some cp.owner) :
    post = pre.updateInput iid inp ∧
    ∃ e, ret = .Err e := by
  obtain ⟨inp0, inp', cp0, hinp0, htok0, hc, rfl⟩ := hstep.2
  rw [hinp] at hinp0
  cases Option.some.inj hinp0
  rw [htok] at htok0
  cases Option.some.inj htok0
  obtain ⟨rfl, e, rfl⟩ := parse_transaction_commit_checkpoint_mismatch hmis hc
  exact ⟨rfl, e, rfl⟩

/-- Single-step `StepGraphM6` preservation for `.session (.commitCheckpoint iid tid)` given the
saved facts (applicable regardless of owner, with no rollback premises):
- Always retains `tid` in `post.tokens` (`post = pre.updateInput iid inp'`).
- Unconditionally preserves `sessionArenaLen` on both name arenas, `clique`, `env.written`, and
  `env.compact_name_intern`.
- On `Ok ()`, restores `inp'.transaction = cp.parent`, pops the top checkpoint frame, and
  preserves `L` and `logicalGet` on all three index maps.
- On `Err e`, keeps `inp'.transaction = inp.transaction`, keeps the top checkpoint frame unpopped,
  and preserves `IndexMapsEq inp inp'`. -/
theorem stepGraphM6_commitCheckpoint_artifact_inv (w64 : System.Platform.numBits = 64)
    {st pre post : MultiProcess.HostState} {hostObs : MultiProcess.HostObs}
    {iid : InputId} {tid : TokenId}
    {ret : MultiProcess.CallReturn (.session (.commitCheckpoint iid tid))}
    {inp : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {bs niBs : List Nat} {b_top ni_top : Nat}
    {snapsN snapsL snapsE : List (Nat × (Kernel.ingest.Index → Option Std.U32))}
    {topN topL topE : Nat × (Kernel.ingest.Index → Option Std.U32)}
    (hstep : StepGraphM6 st ⟨.session (.commitCheckpoint iid tid), pre, ret, post, hostObs⟩)
    (hinp : pre.inputs iid = some inp)
    (htok : pre.tokens tid = some cp)
    (hinv : SessionArtifactInv inp (bs ++ [b_top]) (niBs ++ [ni_top])
      ⟨snapsN ++ [topN], snapsL ++ [topL], snapsE ++ [topE]⟩) :
    ∃ inp' : Kernel.parse.Input,
      post = pre.updateInput iid inp' ∧
      sessionArenaLen inp'.env.names = sessionArenaLen inp.env.names ∧
      sessionArenaLen inp'.env.name_keys = sessionArenaLen inp.env.name_keys ∧
      inp'.clique = inp.clique ∧
      inp'.env.written = inp.env.written ∧
      inp'.env.compact_name_intern = inp.env.compact_name_intern ∧
      (ret = .Ok () →
        inp'.transaction = cp.parent ∧
        SessionArtifactInv inp' bs niBs ⟨snapsN, snapsL, snapsE⟩ ∧
        L inp'.names = L inp.names ∧ logicalGet inp'.names = logicalGet inp.names ∧
        L inp'.levels = L inp.levels ∧ logicalGet inp'.levels = logicalGet inp.levels ∧
        L inp'.exprs = L inp.exprs ∧ logicalGet inp'.exprs = logicalGet inp.exprs) ∧
      (∀ e, ret = .Err e →
        inp'.transaction = inp.transaction ∧
        SessionArtifactInv inp' (bs ++ [b_top]) (niBs ++ [ni_top])
          ⟨snapsN ++ [topN], snapsL ++ [topL], snapsE ++ [topE]⟩ ∧
        IndexMapsEq inp inp') := by
  obtain ⟨inp0, inp', cp0, hinp0, htok0, hc, rfl⟩ := hstep.2
  rw [hinp] at hinp0
  cases Option.some.inj hinp0
  rw [htok] at htok0
  cases Option.some.inj htok0
  obtain ⟨hlenN, hlenK, hclq, hwr, hcni, hok, herr⟩ :=
    parse_transaction_commit_checkpoint_artifact_inv w64 hinv hc
  exact ⟨inp', rfl, hlenN, hlenK, hclq, hwr, hcni, hok, fun e he =>
    ⟨commit_checkpoint_err_tx_dci hc he, herr e he⟩⟩

/-- Single-step `StepGraphM6` owner-mismatch refusal for `.session (.rollbackCheckpoint iid tid)`:
when `inp.transaction ≠ some cp.owner`, the call refuses with `.Err e`, leaves `inp` unchanged,
and drops `tid` from `post.tokens` (`post = (pre.updateInput iid inp).dropToken tid`). -/
theorem stepGraphM6_rollbackCheckpoint_mismatch_refused
    {st pre post : MultiProcess.HostState} {hostObs : MultiProcess.HostObs}
    {iid : InputId} {tid : TokenId}
    {ret : MultiProcess.CallReturn (.session (.rollbackCheckpoint iid tid))}
    {inp : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    (hstep : StepGraphM6 st ⟨.session (.rollbackCheckpoint iid tid), pre, ret, post, hostObs⟩)
    (hinp : pre.inputs iid = some inp)
    (htok : pre.tokens tid = some cp)
    (hmis : inp.transaction ≠ some cp.owner) :
    post = (pre.updateInput iid inp).dropToken tid ∧
    ∃ e, ret = .Err e := by
  obtain ⟨inp0, inp', cp0, hinp0, htok0, hrb, rfl⟩ := hstep.2
  rw [hinp] at hinp0
  cases Option.some.inj hinp0
  rw [htok] at htok0
  cases Option.some.inj htok0
  obtain ⟨rfl, e, rfl⟩ := (parse_transaction_rollback_tx hrb).2 hmis
  exact ⟨rfl, e, rfl⟩

/-- Single-step `StepGraphM6` preservation for `.session (.rollbackCheckpoint iid tid)` on owner
match (with direct saved-frame hypotheses):
- On owner match, every normal return succeeds (`ret = .Ok ()`), drops `tid` from `post.tokens`
  (`post = (pre.updateInput iid inp').dropToken tid`), and restores `inp'.transaction = cp.parent`.
- Preserves `env.written` and `env.compact_name_intern`, pops the top checkpoint frame back to
  `SessionArtifactInv inp' bs niBs ⟨snapsN, snapsL, snapsE⟩`, rewinds
  `sessionArenaLen inp'.env.names = cp.names.val`, clears `clique := none`, and restores `L` and
  `logicalGet` on all three index maps to the saved snapshot. -/
theorem stepGraphM6_rollbackCheckpoint_artifact_inv (w64 : System.Platform.numBits = 64)
    {st pre post : MultiProcess.HostState} {hostObs : MultiProcess.HostObs}
    {iid : InputId} {tid : TokenId}
    {ret : MultiProcess.CallReturn (.session (.rollbackCheckpoint iid tid))}
    {inp : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {bs niBs : List Nat}
    {snapsN snapsL snapsE : List (Nat × (Kernel.ingest.Index → Option Std.U32))}
    {savedLenN savedLenL savedLenE : Nat}
    {savedMapN savedMapL savedMapE : Kernel.ingest.Index → Option Std.U32}
    (hstep : StepGraphM6 st ⟨.session (.rollbackCheckpoint iid tid), pre, ret, post, hostObs⟩)
    (hinp : pre.inputs iid = some inp)
    (htok : pre.tokens tid = some cp)
    (hown : inp.transaction = some cp.owner)
    (hinv : SessionArtifactInv inp (bs ++ [cp.names.val]) (niBs ++ [cp.names.val])
      ⟨snapsN ++ [(savedLenN, savedMapN)],
       snapsL ++ [(savedLenL, savedMapL)],
       snapsE ++ [(savedLenE, savedMapE)]⟩)
    (hpos : 0 < cp.names.val)
    (hle : cp.names.val ≤ sessionArenaLen inp.env.names)
    (hcni : OptionCompactNameInternWF inp.env.compact_name_intern cp.names.val)
    (hbound : ∀ idx v, savedMapN idx = some v → v.val < cp.names.val) :
    ret = .Ok () ∧
    ∃ inp' : Kernel.parse.Input,
      post = (pre.updateInput iid inp').dropToken tid ∧
      inp'.transaction = cp.parent ∧
      inp'.env.written = inp.env.written ∧
      inp'.env.compact_name_intern = inp.env.compact_name_intern ∧
      SessionArtifactInv inp' bs niBs ⟨snapsN, snapsL, snapsE⟩ ∧
      sessionArenaLen inp'.env.names = cp.names.val ∧
      inp'.clique = none ∧
      L inp'.names = savedLenN ∧ logicalGet inp'.names = savedMapN ∧
      L inp'.levels = savedLenL ∧ logicalGet inp'.levels = savedMapL ∧
      L inp'.exprs = savedLenE ∧ logicalGet inp'.exprs = savedMapE := by
  obtain ⟨inp0, inp', cp0, hinp0, htok0, hrb, rfl⟩ := hstep.2
  rw [hinp] at hinp0
  cases Option.some.inj hinp0
  rw [htok] at htok0
  cases Option.some.inj htok0
  obtain ⟨hret, htx'⟩ := (parse_transaction_rollback_tx hrb).1 hown
  obtain ⟨hwr, hcni', hrbOk, _⟩ :=
    parse_transaction_rollback_artifact_inv w64 hinv hpos hle hcni hbound hrb
  obtain ⟨hinv', hlen', hclq', hLN', hlogN', hLL', hlogL', hLE', hlogE'⟩ := hrbOk hret
  exact ⟨hret, inp', rfl, htx', hwr, hcni', hinv', hlen', hclq',
    hLN', hlogN', hLL', hlogL', hLE', hlogE'⟩

end Layered.Stateful
