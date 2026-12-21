module

public import LeapRefinement.Reader.IndexRollback
public import LeapRefinement.Reader.IndexFresh
public import LeapRefinement.Reader.SessionLifecycle

/-!
# Session-Level Nested IndexMap Rollback and No-Replacement Bridge

Bridges `SessionLifecycle`'s single-level `SessionIndexMapRollbackBounded` and
`sessionIndexMapDenseGet` pointwise to `IndexBounds.slot` and `IndexRollback.NestedUndoWF`
(without introducing any third lookup definition), and lifts nested checkpoint, commit,
rollback, and record ingestion across `parse.Input` (`new`, `name_record`, `level_record`,
`expr_record`, `commit_term`, `checkpoint_after_flush`, `checkpoint`, `commit_checkpoint`,
`rollback`) plus exact-prefix fast-path pushes (`Exact.natural` + `IndexMap.fresh` +
`IndexMap.push_fresh`).

`SessionIndexNestedWF` includes `NoDenseReplacements` (`u.replacements.val = []` whenever
`m.undo = some u`) as part of the session invariant: it is established initially (e.g., on
`parse.Input.new`, where `undo = none`) and preserved across `name_record`, `level_record`,
and `expr_record` via their `IndexMap.contains_key = .ok false` guards, across exact-prefix
`push_fresh` hits (where `IndexBounds.fresh_natural` supplies room `L m < Usize.max` and
`ClearNext m`), and across `begin`, `commit`, and `rollback`. It is not derived retroactively
for an arbitrary prior undo log.

Under `NestedUndoWF m (snaps ++ [(savedLen, savedMap)])`, `NoDenseReplacements m`,
`w64 : System.Platform.numBits = 64`, and a value bound `hbound` on the top saved snapshot
`savedMap`, `sessionIndexMapRollbackBounded_of_nested_no_replacements` yields
`SessionIndexMapRollbackBounded m bound` for the active top checkpoint even after arbitrary
inner `commit_checkpoint` steps and outer rollbacks. Explicit checkpoint corollaries
(`parse_transaction_checkpoint_after_flush_saved_bound` and
`parse_transaction_checkpoint_saved_bound`) derive `hbound` for the saved pre-checkpoint
`logicalGet self.names` against `cp.names.val` on `r = .Ok cp` using `w64`, `SessionCoreWF`,
both `SessionArenaFlatOK` hypotheses, `SessionIndexNestedWF`, post-state `SessionCoreWF` and
`Bounded`, and invariance of `logicalGet` across `flush` and `begin` (with no assumed `cp`
alignment). All results are normal-return implications.
-/

@[expose] public section

namespace LeapRefinement.Reader.SessionIndexRollback

open Aeneas Aeneas.Std Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models
open LeapRefinement.Reader
open LeapRefinement.Reader.IndexBounds
open LeapRefinement.Reader.IndexRollback

/-! ## Section 1: Pointwise Bridge (`SessionLifecycle` ↔ `IndexBounds`/`IndexRollback`) -/

/-- Exact equality of `SessionLifecycle.sessionU32OfNat` and `IndexBounds.identityAt`. -/
theorem sessionU32OfNat_eq_identityAt (j : Nat) :
    sessionU32OfNat j = identityAt j := by
  apply UScalar.eq_of_val_eq
  change (BitVec.ofNat 32 j).toNat = j % 2 ^ 32
  exact BitVec.toNat_ofNat j 32

/-- Pointwise agreement between `SessionLifecycle.sessionIndexMapDenseGet` and
`IndexBounds.slot` (no third lookup definition). -/
theorem sessionIndexMapDenseGet_eq_slot (m : parse.IndexMap) (j : Nat) :
    sessionIndexMapDenseGet m.identity.val m.dense.val j = slot m j := by
  unfold sessionIndexMapDenseGet slot
  by_cases h : j < m.identity.val
  · simp [h, sessionU32OfNat_eq_identityAt]
  · simp [h]

/-- Exact equality of dense replay helpers. -/
theorem sessionReplayIndexDense_eq_replayDense :
    sessionReplayIndexDense = replayDense := rfl

/-- Exact equality of sparse replay helpers. -/
theorem sessionReplayIndexSparse_eq_replaySparse :
    sessionReplayIndexSparse = replaySparse := rfl

/-- Every dense slot strictly below `L m` is occupied. -/
theorem slot_isSome_of_lt_L {m : parse.IndexMap} {j : Nat} (hlt : j < L m) :
    (slot m j).isSome = true := by
  unfold slot
  by_cases hid : j < m.identity.val
  · simp [hid]
  · have hidx : j - m.identity.val < m.dense.val.length := by unfold L at hlt; omega
    simp [hid, List.getElem?_eq_getElem hidx]

/-- Under `Bounded m`, `logicalGet m idx = none` rules out any small key below `L m`. -/
theorem logicalGet_eq_none_implies_ge_L {m : parse.IndexMap} {idx : ingest.Index}
    (hnone : logicalGet m idx = none) :
    ∀ n : Std.U64, idx = .Small n → L m ≤ n.val := by
  intro n hEq
  subst hEq
  by_contra hlt
  have hlt' : n.val < L m := Nat.lt_of_not_ge hlt
  simp only [logicalGet, hlt', ↓reduceIte] at hnone
  have hsome := slot_isSome_of_lt_L hlt'
  rw [hnone] at hsome
  cases hsome

/-- Under `Bounded m` on 64-bit, `parse.IndexMap.contains_key m idx = .ok false` directly
implies that `idx` cannot be a small key below `L m`. -/
theorem contains_key_false_implies_ge_L (w64 : System.Platform.numBits = 64)
    {m : parse.IndexMap} {idx : ingest.Index}
    (b : Bounded m) (hck : m.contains_key idx = .ok false) :
    ∀ n : Std.U64, idx = .Small n → L m ≤ n.val := by
  unfold parse.IndexMap.contains_key at hck
  rw [get_eq_logicalGet w64 b idx, Std.bind_ok] at hck
  have his : core.option.Option.is_some (logicalGet m idx) = false := Result.ok_injective hck
  have hnone : logicalGet m idx = none := by
    cases h : logicalGet m idx with
    | none => rfl
    | some _ => simp [core.option.Option.is_some, h] at his
  exact logicalGet_eq_none_implies_ge_L hnone

/-- Under `Bounded m` on 64-bit, `SessionIndexMapValuesBounded m bound` is equivalent to every
value reachable via `logicalGet m` being strictly below `bound`. -/
theorem sessionIndexMapValuesBounded_iff_logicalGet (w64 : System.Platform.numBits = 64)
    {m : parse.IndexMap} {bound : Nat} (b : Bounded m) :
    SessionIndexMapValuesBounded m bound ↔
      ∀ idx v, logicalGet m idx = some v → v.val < bound := by
  have hmax64 : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, w64]
  constructor
  · rintro ⟨hidB, hdB, hspB⟩ idx v hv
    cases idx with
    | Big k =>
      simp only [logicalGet] at hv
      unfold FiniteMap.lookup at hv
      cases hf : m.sparse.contents.entries.find? (fun p =>
          @decide (p.1 = .Big k) (Classical.propDecidable _)) with
      | none => simp [hf] at hv
      | some p =>
        simp only [hf, Option.map_some, Option.some.injEq] at hv
        subst hv
        exact hspB p (List.mem_of_find?_eq_some hf)
    | Small n =>
      simp only [logicalGet] at hv
      split at hv
      · rename_i hltL
        unfold slot at hv
        by_cases hltId : n.val < m.identity.val
        · simp only [hltId, ↓reduceIte, Option.some.injEq] at hv
          subst hv
          have hval : (identityAt n.val).val = n.val :=
            Nat.mod_eq_of_lt (hltId.trans_le b.1)
          omega
        · simp only [hltId, ↓reduceIte] at hv
          exact hdB v (List.mem_of_getElem? hv)
      · unfold FiniteMap.lookup at hv
        cases hf : m.sparse.contents.entries.find? (fun p =>
            @decide (p.1 = .Small n) (Classical.propDecidable _)) with
        | none => simp [hf] at hv
        | some p =>
          simp only [hf, Option.map_some, Option.some.injEq] at hv
          subst hv
          exact hspB p (List.mem_of_find?_eq_some hf)
  · intro hlog
    refine ⟨?_, ?_, ?_⟩
    · by_cases h0 : m.identity.val = 0
      · omega
      · have hpred : m.identity.val - 1 < m.identity.val := by omega
        have hlt64 : m.identity.val - 1 < 2 ^ 64 := by
          have := b.1; omega
        let k : Std.U64 := U64.ofNatCore (m.identity.val - 1) hlt64
        have hkVal : k.val = m.identity.val - 1 := rfl
        have hltL : k.val < L m := by unfold L; omega
        obtain ⟨x, hslot, hxVal⟩ := slot_identity b (show k.val < m.identity.val by omega)
        have hget : logicalGet m (.Small k) = some x := by
          simp [logicalGet, hltL, hslot]
        have hxB := hlog (.Small k) x hget
        omega
    · intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      have hpos : m.identity.val + i < L m := by unfold L; omega
      have hlt64 : m.identity.val + i < 2 ^ 64 := by
        have := b.2.1; omega
      let k : Std.U64 := U64.ofNatCore (m.identity.val + i) hlt64
      have hkVal : k.val = m.identity.val + i := rfl
      have hnotId : ¬ (k.val < m.identity.val) := by omega
      have hget : logicalGet m (.Small k) = some m.dense.val[i] := by
        simp [logicalGet, show k.val < L m by omega, slot, hnotId,
          show k.val - m.identity.val = i by omega, List.getElem?_eq_getElem hi]
      exact hlog (.Small k) m.dense.val[i] hget
    · intro p hp
      have hlook : m.sparse.contents.lookup p.1 = some p.2 := by
        -- Unique keys in `FiniteMap` yield `lookup p.1 = some p.2`.
        have go : ∀ (l : List (ingest.Index × Std.U32)), (l.map Prod.fst).Nodup →
            p ∈ l → (l.find? (fun q =>
              @decide (q.1 = p.1) (Classical.propDecidable _))).map Prod.snd = some p.2 := by
          intro l hnd hmem
          induction l with
          | nil => cases hmem
          | cons q qs ih =>
            simp only [List.map_cons, List.nodup_cons] at hnd
            rcases hnd with ⟨hnot, hnd'⟩
            simp only [List.find?_cons]
            rcases List.mem_cons.mp hmem with rfl | htail
            · simp
            · have hne : q.1 ≠ p.1 := by
                intro heq; apply hnot
                exact List.mem_map.mpr ⟨p, htail, heq.symm⟩
              simp only [hne, decide_false]
              exact ih hnd' htail
        exact go m.sparse.contents.entries m.sparse.contents.unique hp
      cases hk : p.1 with
      | Big k =>
        exact hlog (.Big k) p.2 (by simp [logicalGet, ← hk, hlook])
      | Small n =>
        have hge : L m ≤ n.val := b.2.2 n p.2 (by rwa [← hk])
        have hnotLt : ¬ (n.val < L m) := by omega
        exact hlog (.Small n) p.2 (by simp [logicalGet, hnotLt, ← hk, hlook])

/-! ## Section 2: No-Replacement Invariant (`NoDenseReplacements`) and Rollback Bridge -/

/-- Session index maps never overwrite existing dense slots, so any open undo log has an empty
`replacements` vector. -/
def NoDenseReplacements (m : parse.IndexMap) : Prop :=
  ∀ u, m.undo = some u → u.replacements.val = []

theorem no_replacements_of_none {m : parse.IndexMap} (h : m.undo = none) :
    NoDenseReplacements m := by
  intro u hu; rw [h] at hu; cases hu

theorem no_replacements_default {m : parse.IndexMap}
    (h : parse.IndexMap.Insts.CoreDefaultDefault.default = .ok m) :
    NoDenseReplacements m := by
  unfold parse.IndexMap.Insts.CoreDefaultDefault.default at h
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default, Std.bind_ok] at h
  cases Result.ok_injective h
  exact no_replacements_of_none rfl

theorem no_replacements_begin {m m' : parse.IndexMap}
    (hnr : NoDenseReplacements m) (h : m.begin = .ok m') :
    NoDenseReplacements m' := by
  unfold parse.IndexMap.begin at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases hu : m.undo with
  | none =>
    rw [hu] at h
    rcases bind_eq_ok h with ⟨iu, hiu, h⟩
    cases Result.ok_injective h
    unfold parse.IndexUndo.Insts.CoreDefaultDefault.default at hiu
    rcases bind_eq_ok hiu with ⟨vr, hvr, hiu⟩
    rcases bind_eq_ok hiu with ⟨_, _, hiu⟩
    rcases bind_eq_ok hiu with ⟨_, _, hiu⟩
    cases Result.ok_injective hiu
    unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hvr
    cases Result.ok_injective hvr
    intro u hu'; cases Option.some.inj hu'; rfl
  | some u =>
    rw [hu] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    cases Result.ok_injective h
    intro u' hu'; cases Option.some.inj hu'
    exact hnr u hu

theorem no_replacements_commit {m m' : parse.IndexMap}
    (hnr : NoDenseReplacements m) (h : m.commit = .ok m') :
    NoDenseReplacements m' := by
  unfold parse.IndexMap.commit at h
  cases hu : m.undo with
  | none =>
    rw [hu] at h
    rcases bind_eq_ok h with ⟨⟨o, _⟩, hasm, h⟩
    simp only [core.option.Option.as_mut] at hasm
    rcases Prod.mk.inj (Result.ok_injective hasm) with ⟨rfl, -⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, hexp, _⟩
    simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
  | some u =>
    rw [hu] at h
    rcases bind_eq_ok h with ⟨⟨o, as_mut_back⟩, hasm, h⟩
    simp only [core.option.Option.as_mut] at hasm
    rcases Prod.mk.inj (Result.ok_injective hasm) with ⟨rfl, rfl⟩
    rcases bind_eq_ok h with ⟨⟨u0, exp_back⟩, hexp, h⟩
    simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
    rcases Prod.mk.inj (Result.ok_injective hexp) with ⟨rfl, rfl⟩
    rcases bind_eq_ok h with ⟨⟨cp, _⟩, _, h⟩
    cases cp with
    | none =>
      cases Result.ok_injective h; exact no_replacements_of_none rfl
    | some _ =>
      cases Result.ok_injective h
      intro u' hu'; cases Option.some.inj hu'
      exact hnr u hu

theorem no_replacements_push_fresh {m m' : parse.IndexMap} {v : Std.U32}
    (hnr : NoDenseReplacements m) (h : m.push_fresh v = .ok m') :
    NoDenseReplacements m' := by
  have huEq : m'.undo = m.undo := by
    unfold parse.IndexMap.push_fresh at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    split at h
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      split at h
      · rcases bind_eq_ok h with ⟨_, _, h⟩; cases Result.ok_injective h; rfl
      · rcases bind_eq_ok h with ⟨_, _, h⟩; cases Result.ok_injective h; rfl
    · rcases bind_eq_ok h with ⟨_, _, h⟩; cases Result.ok_injective h; rfl
  intro u hu; exact hnr u (huEq ▸ hu)

theorem no_replacements_materialize {m m' : parse.IndexMap}
    (hnr : NoDenseReplacements m) (h : m.materialize_identity = .ok m') :
    NoDenseReplacements m' := by
  have huEq : m'.undo = m.undo := by
    unfold parse.IndexMap.materialize_identity at h
    split at h
    · cases Result.ok_injective h; rfl
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h; rfl
  intro u hu; exact hnr u (huEq ▸ hu)

theorem no_replacements_rollback {m m' : parse.IndexMap}
    (hnr : NoDenseReplacements m) (h : m.rollback = .ok m') :
    NoDenseReplacements m' := by
  unfold parse.IndexMap.rollback at h
  cases hu : m.undo with
  | none =>
    rw [hu] at h
    rcases bind_eq_ok h with ⟨⟨o, _⟩, hasm, h⟩
    simp only [core.option.Option.as_mut] at hasm
    rcases Prod.mk.inj (Result.ok_injective hasm) with ⟨rfl, -⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, hexp, _⟩
    simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
  | some u =>
    rw [hu] at h
    rcases bind_eq_ok h with ⟨⟨o, as_mut_back⟩, hasm, h⟩
    simp only [core.option.Option.as_mut] at hasm
    rcases Prod.mk.inj (Result.ok_injective hasm) with ⟨rfl, rfl⟩
    rcases bind_eq_ok h with ⟨⟨u0, exp_back⟩, hexp, h⟩
    simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
    rcases Prod.mk.inj (Result.ok_injective hexp) with ⟨rfl, rfl⟩
    rcases bind_eq_ok h with ⟨⟨cp, v⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨pd, repl, sp⟩, _, h⟩
    have huNil : u.replacements.val = [] := hnr u hu
    have hloop0 : ∀ (id repl0 : Std.Usize) (d d' : alloc.vec.Vec Std.U32)
        (iu iu' : parse.IndexUndo),
        iu.replacements.val = [] →
        parse.IndexMap.rollback_loop0 id d iu repl0 = .ok (d', iu') →
        iu'.replacements.val = [] := by
      intro id repl0 d d' iu iu' hr h0
      unfold parse.IndexMap.rollback_loop0 at h0
      have hlen : (alloc.vec.Vec.len iu.replacements).val = 0 := by simp [alloc.vec.Vec.len, hr]
      have hnot : ¬ (alloc.vec.Vec.len iu.replacements > repl0) := by
        change ¬ (repl0.val < (alloc.vec.Vec.len iu.replacements).val); omega
      simp only [hnot, ↓reduceIte] at h0
      rcases Prod.mk.inj (Result.ok_injective h0) with ⟨-, rfl⟩
      exact hr
    have hloop1 : ∀ (sp0 : Std.Usize)
        (hm hm' : std.collections.hash.map.HashMap ingest.Index Std.U32
          rustc_hash.FxBuildHasher alloc.alloc.Global)
        (iu iu' : parse.IndexUndo),
        iu.replacements.val = [] →
        parse.IndexMap.rollback_loop1 hm iu sp0 = .ok (hm', iu') →
        iu'.replacements.val = [] := by
      intro sp0
      partial_induct Kernel.parse.IndexMap.rollback_loop1
      intro loop ih hm hm' iu iu' hr h1
      dsimp only at h1
      by_cases hgt : alloc.vec.Vec.len iu.sparse > sp0
      · simp only [hgt, ↓reduceIte] at h1
        rcases bind_eq_ok h1 with ⟨⟨_, vs1⟩, _, h1⟩
        rcases bind_eq_ok h1 with ⟨⟨_, old⟩, _, h1⟩
        cases old with
        | none =>
          rcases bind_eq_ok h1 with ⟨⟨_, hm1⟩, _, h1⟩
          exact ih hm1 hm' { iu with sparse := vs1 } iu' hr h1
        | some _ =>
          rcases bind_eq_ok h1 with ⟨⟨_, hm1⟩, _, h1⟩
          exact ih hm1 hm' { iu with sparse := vs1 } iu' hr h1
      · simp only [hgt, ↓reduceIte] at h1
        rcases Prod.mk.inj (Result.ok_injective h1) with ⟨-, rfl⟩
        exact hr
    rcases bind_eq_ok h with ⟨⟨_, iu⟩, h0, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, iu1⟩, h1, h⟩
    have hiuNil : iu.replacements.val = [] :=
      hloop0 m.identity repl m.dense _ { u with checkpoints := v } iu huNil h0
    have hiu1Nil : iu1.replacements.val = [] := hloop1 _ _ _ _ _ hiuNil h1
    cases cp with
    | none =>
      simp only [core.option.Option.is_some] at h
      cases Result.ok_injective h
      exact no_replacements_of_none rfl
    | some _ =>
      simp only [core.option.Option.is_some] at h
      cases Result.ok_injective h
      intro u' hu'; cases Option.some.inj hu'
      exact hiu1Nil

/-- When `idx` is not a small key below `L m`, `parse.IndexMap.insert m idx v` never enters the
dense-replacement arm and preserves `NoDenseReplacements`. -/
theorem no_replacements_insert_of_ge_L (w64 : System.Platform.numBits = 64)
    {m m' : parse.IndexMap} {idx : ingest.Index} {v : Std.U32}
    (b : Bounded m) (hnr : NoDenseReplacements m)
    (hge : ∀ n : Std.U64, idx = .Small n → L m ≤ n.val)
    (h : m.insert idx v = .ok m') :
    NoDenseReplacements m' := by
  unfold parse.IndexMap.insert at h
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  cases s with
  | inr res =>
    cases Result.ok_injective h
    cases idx with
    | Big k => cases Result.ok_injective hs
    | Small n =>
      obtain ⟨k, conv, eq⟩ := convert w64 n
      obtain ⟨l, hl, val⟩ := len_exact b
      have hnotLt : ¬ k < l := by
        change ¬ k.val < l.val
        have := hge n rfl
        omega
      simp only [conv, Std.bind_ok, hl, ite_eq_right hnotLt] at hs
      split at hs
      · split at hs
        · rcases bind_eq_ok hs with ⟨⟨old, hm⟩, _, hs⟩
          cases hu : m.undo with
          | none =>
            rw [hu] at hs
            rcases bind_eq_ok hs with ⟨r, hpf, hs⟩
            cases Sum.inr.inj (Result.ok_injective hs)
            exact no_replacements_push_fresh (no_replacements_of_none rfl) hpf
          | some u =>
            rw [hu] at hs
            cases old with
            | some _ =>
              simp only [core.option.Option.is_some] at hs
              rcases bind_eq_ok hs with ⟨vs, _, hs⟩
              rcases bind_eq_ok hs with ⟨r, hpf, hs⟩
              cases Sum.inr.inj (Result.ok_injective hs)
              exact no_replacements_push_fresh
                (fun u' hu' => by cases Option.some.inj hu'; exact hnr u hu) hpf
            | none =>
              simp only [core.option.Option.is_some] at hs
              rcases bind_eq_ok hs with ⟨r, hpf, hs⟩
              cases Sum.inr.inj (Result.ok_injective hs)
              exact no_replacements_push_fresh (fun u' hu' => hnr u' (hu ▸ hu')) hpf
        · cases Result.ok_injective hs
      · cases Result.ok_injective hs
  | inl idx1 =>
    -- Sparse path: `hs` does not modify `m`, then sparse insert only touches `u.sparse`.
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨uk, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    cases uk with
    | none =>
      cases Result.ok_injective h
      exact hnr
    | some _ =>
      cases hu : m.undo with
      | none =>
        rw [hu] at h
        simp [core.option.Option.as_mut, core.option.Option.unwrapMut0T0] at h
      | some u =>
        rw [hu] at h
        simp [core.option.Option.as_mut, core.option.Option.unwrapMut0T0] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        cases Result.ok_injective h
        intro u' hu'; cases Option.some.inj hu'
        exact hnr u hu

/-- Direct derivation of `NoDenseReplacements` across `parse.IndexMap.insert` from
`parse.IndexMap.contains_key = .ok false` — zero caller premises. -/
theorem no_replacements_insert_of_contains_key_false (w64 : System.Platform.numBits = 64)
    {m m' : parse.IndexMap} {idx : ingest.Index} {v : Std.U32}
    (b : Bounded m) (hnr : NoDenseReplacements m)
    (hck : m.contains_key idx = .ok false)
    (h : m.insert idx v = .ok m') :
    NoDenseReplacements m' :=
  no_replacements_insert_of_ge_L w64 b hnr (contains_key_false_implies_ge_L w64 b hck) h

/-- Under `NestedUndoWF m (snaps ++ [(savedLen, savedMap)])` and `NoDenseReplacements m`,
if every value in the top snapshot `savedMap` is `< bound`, then
`SessionIndexMapRollbackBounded m bound` holds unconditionally — even after arbitrary
inner `commit`s, inserts, and materializations. -/
theorem sessionIndexMapRollbackBounded_of_nested_no_replacements
    (w64 : System.Platform.numBits = 64)
    {m : parse.IndexMap} {snaps : List (Nat × (ingest.Index → Option Std.U32))}
    {savedLen : Nat} {savedMap : ingest.Index → Option Std.U32} {bound : Nat}
    (hwf : NestedUndoWF m (snaps ++ [(savedLen, savedMap)]))
    (hnr : NoDenseReplacements m)
    (hbound : ∀ idx v, savedMap idx = some v → v.val < bound) :
    SessionIndexMapRollbackBounded m bound := by
  have hmax64 : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, w64]
  intro u hu
  rcases hwf with ⟨bm, hrest⟩
  simp only [hu] at hrest
  rcases hrest with ⟨hgeId, hchain, hlenS, hsnaps⟩
  have huNil : u.replacements.val = [] := hnr u hu
  have hfsLast : (undoFrames u).getLast? =
      some (u.dense.val,
        ((u.checkpoints.val.getLast?).getD (0#usize, 0#usize, 0#usize)).2.1.val,
        ((u.checkpoints.val.getLast?).getD (0#usize, 0#usize, 0#usize)).2.2.val) := by
    unfold undoFrames
    have go : ∀ (cps : List (Std.Usize × Std.Usize × Std.Usize))
        (r0 s0 d : Nat),
        (undoFramesAux cps r0 s0 d).getLast? =
          some (d,
            match cps.getLast? with
            | none => r0
            | some c => c.2.1.val,
            match cps.getLast? with
            | none => s0
            | some c => c.2.2.val) := by
      intro cps
      induction cps with
      | nil => intro r0 s0 d; simp [undoFramesAux]
      | cons c cs ih =>
        intro r0 s0 d
        cases cs with
        | nil => simp [undoFramesAux]
        | cons c2 cs2 =>
          simp only [undoFramesAux, List.getLast?_cons_cons]
          exact ih c.2.1.val c.2.2.val d
    have h := go u.checkpoints.val 0 0 u.dense.val
    cases hgl : u.checkpoints.val.getLast? with
    | none => simpa [hgl] using h
    | some c => simpa [hgl] using h
  set cut := (u.checkpoints.val.getLast?).getD (0#usize, 0#usize, 0#usize)
  set replStart := cut.2.1.val
  set sparseStart := cut.2.2.val
  have hneF : undoFrames u ≠ [] := by
    intro hnil; rw [hnil] at hfsLast; cases hfsLast
  have hfsEq : undoFrames u = (undoFrames u).dropLast ++ [(u.dense.val, replStart, sparseStart)] := by
    have h := (List.dropLast_append_getLast hneF).symm
    have hgl : (undoFrames u).getLast hneF = (u.dense.val, replStart, sparseStart) := by
      rw [List.getLast?_eq_some_getLast hneF] at hfsLast
      exact Option.some.inj hfsLast
    rwa [hgl] at h
  have htopSeg : SegmentOK u (u.dense.val, replStart, sparseStart)
      (L m, u.replacements.val.length, u.sparse.val.length) := by
    have h2 : undoFrames u ++ [(L m, u.replacements.val.length, u.sparse.val.length)] =
        (undoFrames u).dropLast ++
          [(u.dense.val, replStart, sparseStart),
           (L m, u.replacements.val.length, u.sparse.val.length)] := by
      conv_lhs => rw [hfsEq]
      simp [List.append_assoc]
    rw [h2] at hchain
    -- Extract the last adjacent pair from `hchain`.
    have extract : ∀ (xs : List (Nat × Nat × Nat)) (a b : Nat × Nat × Nat),
        AdjacentChain (SegmentOK u) (xs ++ [a, b]) → SegmentOK u a b := by
      intro xs a b hc
      induction xs with
      | nil => exact hc.1
      | cons x xs ih =>
        cases xs with
        | nil => exact hc.2.1
        | cons x2 xs2 => exact ih hc.2
    exact extract _ _ _ hchain
  have htopSnap : u.dense.val = savedLen ∧
      replayMap m u.dense.val (u.replacements.val.drop replStart)
        (u.sparse.val.drop sparseStart) = savedMap := by
    have hlenEq : (undoFrames u).length = snaps.length + 1 := by
      simp only [List.length_append, List.length_singleton] at hlenS; omega
    have hidxF : snaps.length < (undoFrames u).length := by omega
    have hidxS : snaps.length < (snaps ++ [(savedLen, savedMap)]).length := by simp
    have h1 := hsnaps snaps.length hidxF hidxS
    have hgetF : (undoFrames u)[snaps.length]'hidxF = (u.dense.val, replStart, sparseStart) := by
      have hgl : (undoFrames u).getLast hneF = (u.dense.val, replStart, sparseStart) := by
        rw [List.getLast?_eq_some_getLast hneF] at hfsLast
        exact Option.some.inj hfsLast
      rw [List.getLast_eq_getElem] at hgl
      have hidxEq : snaps.length = (undoFrames u).length - 1 := by omega
      simp only [hidxEq]
      exact hgl
    have hgetS : (snaps ++ [(savedLen, savedMap)])[snaps.length]'hidxS = (savedLen, savedMap) := by
      rw [List.getElem_append_right (Nat.le_refl _)]; simp
    rw [hgetF, hgetS] at h1
    exact ⟨h1.1.symm, h1.2⟩
  rcases htopSeg with ⟨hdLeL, hrLe, hsLe, _, hspGe⟩
  dsimp only at hdLeL hrLe hsLe hspGe
  rcases htopSnap with ⟨hdEqSaved, hrepEqSaved⟩
  have hdropRepl : u.replacements.val.drop replStart = [] := by simp [huNil]
  refine ⟨hrLe, hsLe, ?_, hdLeL, ?_, ?_, ?_⟩
  · -- `min u.dense.val m.identity.val ≤ bound`
    by_cases h0 : min u.dense.val m.identity.val = 0
    · omega
    · have hpred : min u.dense.val m.identity.val - 1 < min u.dense.val m.identity.val := by omega
      have hlt64 : min u.dense.val m.identity.val - 1 < 2 ^ 64 := by
        have := bm.1; omega
      let k : Std.U64 := U64.ofNatCore (min u.dense.val m.identity.val - 1) hlt64
      have hkVal : k.val = min u.dense.val m.identity.val - 1 := rfl
      have hltD : k.val < u.dense.val := by omega
      have hltId : k.val < m.identity.val := by omega
      obtain ⟨x, hslot, hxVal⟩ := slot_identity bm hltId
      have hsaved : savedMap (.Small k) = some x := by
        rw [← hrepEqSaved]
        unfold replayMap
        simp only [hltD, ↓reduceIte, hdropRepl, replayDense_nil]
        exact hslot
      have hxB := hbound (.Small k) x hsaved
      omega
  · -- `∀ p ∈ u.replacements.val.drop replStart, ...` (vacuous since `drop = []`)
    intro p hp; rw [hdropRepl] at hp; cases hp
  · -- Dense slots in `[m.identity.val, u.dense.val)`
    intro j _ hltD x hx
    have hlt64 : j < 2 ^ 64 := by
      have := bm.2.1; omega
    let k : Std.U64 := U64.ofNatCore j hlt64
    have hkVal : k.val = j := rfl
    rw [sessionReplayIndexDense_eq_replayDense, hdropRepl, replayDense_nil,
      sessionIndexMapDenseGet_eq_slot] at hx
    have hsaved : savedMap (.Small k) = some x := by
      rw [← hrepEqSaved]
      unfold replayMap
      simp only [show k.val < u.dense.val by omega, ↓reduceIte, hdropRepl, replayDense_nil]
      rw [hkVal]; exact hx
    exact hbound (.Small k) x hsaved
  · -- Sparse replay values
    intro k v hv
    rw [sessionReplayIndexSparse_eq_replaySparse] at hv
    cases k with
    | Big b =>
      have hsaved : savedMap (.Big b) = some v := by
        rw [← hrepEqSaved]; simpa [replayMap] using hv
      exact hbound (.Big b) v hsaved
    | Small n =>
      by_cases hltD : n.val < u.dense.val
      · exfalso
        have hnoneBase : m.sparse.contents.lookup (.Small n) = none := by
          cases hlk : m.sparse.contents.lookup (.Small n) with
          | none => rfl
          | some w =>
            have hgeL := (separated_iff_lookup.mp bm.2.2) n w hlk
            omega
        have hnoneRep : replaySparse (u.sparse.val.drop sparseStart)
            m.sparse.contents.lookup (.Small n) = none := by
          rw [replaySparse_unchanged_of_forall_ne]
          · exact hnoneBase
          · intro e he hEq
            have hgeD := hspGe e he n hEq
            omega
        rw [hnoneRep] at hv
        cases hv
      · have hsaved : savedMap (.Small n) = some v := by
          rw [← hrepEqSaved]
          unfold replayMap
          simp only [hltD, ↓reduceIte]
          exact hv
        exact hbound (.Small n) v hsaved

/-! ## Section 3: Exact-Prefix Fast Path and General Session Handlers -/

/-- Exact-prefix fast-path push (`Exact.natural` + `IndexMap.fresh` + `IndexMap.push_fresh`)
preserves `NestedUndoWF` and `NoDenseReplacements`, with `L m < Usize.max` and `ClearNext m`
derived directly from `Exact.natural` and `IndexMap.fresh` (no caller premises). -/
theorem nested_undo_wf_push_fresh_of_exact_natural (w64 : System.Platform.numBits = 64)
    {m m' : parse.IndexMap} {snaps : List (Nat × (ingest.Index → Option Std.U32))}
    {c c' : ingest.Exact} {n : Std.U64} {v : Std.U32}
    (hwf : NestedUndoWF m snaps) (hnr : NoDenseReplacements m)
    (hread : c.natural = .ok (some n, c'))
    (hfresh : m.fresh n = .ok (some ()))
    (hpf : m.push_fresh v = .ok m') :
    NestedUndoWF m' snaps ∧ NoDenseReplacements m' ∧
    n.val = L m ∧ L m' = L m + 1 ∧
    ∀ idx, logicalGet m' idx =
      match idx with
      | .Small k => if k.val = L m then some v else logicalGet m (.Small k)
      | .Big b => logicalGet m (.Big b) := by
  obtain ⟨_, hkey, _⟩ := fresh_absent w64 hwf.1 hfresh
  obtain ⟨hroom, hclear⟩ := fresh_natural w64 hwf.1 hread hfresh
  obtain ⟨hwf', hL'⟩ := nested_undo_wf_push_fresh w64 hwf hroom hclear hpf
  obtain ⟨_, _, hlog'⟩ := logicalGet_push_fresh w64 hwf.1 hroom hclear hpf
  exact ⟨hwf', no_replacements_push_fresh hnr hpf, hkey, hL', hlog'⟩

/-- Snapshot stack for the three session index maps (`names`, `levels`, `exprs`). -/
structure SessionIndexSnaps where
  names : List (Nat × (ingest.Index → Option Std.U32))
  levels : List (Nat × (ingest.Index → Option Std.U32))
  exprs : List (Nat × (ingest.Index → Option Std.U32))

/-- Combined nested-undo and no-replacement invariant for all three index maps of `parse.Input`. -/
def SessionIndexNestedWF (self : parse.Input) (snaps : SessionIndexSnaps) : Prop :=
  NestedUndoWF self.names snaps.names ∧ NoDenseReplacements self.names ∧
  NestedUndoWF self.levels snaps.levels ∧ NoDenseReplacements self.levels ∧
  NestedUndoWF self.exprs snaps.exprs ∧ NoDenseReplacements self.exprs

private theorem from_iter_seed_zero_nested (w64 : System.Platform.numBits = 64)
    {m : parse.IndexMap}
    (h : parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter
        (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter (ingest.Index × Std.U32) 1#usize)
        (Array.make 1#usize [(ingest.Index.Small 0#u64, 0#u32)]) = .ok m) :
    NestedUndoWF m [] ∧ NoDenseReplacements m ∧ L m = 1 := by
  unfold parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter at h
  rcases bind_eq_ok h with ⟨m0, hdef, h⟩
  rcases bind_eq_ok h with ⟨it0, hit0, h⟩
  have hit0' : it0 = ⟨[(ingest.Index.Small 0#u64, 0#u32)]⟩ := by
    unfold Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter
      Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at hit0
    exact (Result.ok_injective hit0).symm
  subst hit0'
  rw [parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop.eq_def] at h
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    StdModel.arrayIterator, StdModel.arrayNext, Std.bind_ok] at h
  rcases bind_eq_ok h with ⟨m1, hins, h⟩
  rw [parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop.eq_def] at h
  simp only [StdModel.arrayNext, Std.bind_ok] at h
  cases Result.ok_injective h
  obtain ⟨hwf0, hL0⟩ := nested_undo_wf_default hdef
  have hnr0 := no_replacements_default hdef
  obtain ⟨hwf1, hL1⟩ := nested_undo_wf_insert w64 hwf0 hins
  have hnr1 := no_replacements_insert_of_ge_L w64 hwf0.1 hnr0 (by intro n hEq; cases hEq; omega) hins
  have hmax64 : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, w64]
  have hL1Eq : L m = 1 := by
    have hroom : L m0 < Usize.max := by omega
    rw [afterInsert, ite_eq_left ⟨by simp [hL0], hroom⟩, hL0] at hL1
    exact hL1
  exact ⟨hwf1, hnr1, hL1Eq⟩

/-- Fresh `parse.Input.new` establishes `SessionIndexNestedWF` with empty checkpoint stacks and
exact initial lengths (`names`: 1, `levels`: 1, `exprs`: 0). -/
theorem parse_input_new_index_nested_wf (w64 : System.Platform.numBits = 64)
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {s : parse.Input} (h : parse.Input.new threads = .ok s) :
    SessionIndexNestedWF s ⟨[], [], []⟩ ∧
    L s.names = 1 ∧ L s.levels = 1 ∧ L s.exprs = 0 := by
  unfold parse.Input.new at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨im, him, h⟩
  rcases bind_eq_ok h with ⟨im1, him1, h⟩
  rcases bind_eq_ok h with ⟨im2, him2, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  obtain ⟨hwfN, hnrN, hLN⟩ := from_iter_seed_zero_nested w64 him
  obtain ⟨hwfL, hnrL, hLL⟩ := from_iter_seed_zero_nested w64 him1
  obtain ⟨hwfE, hLE⟩ := nested_undo_wf_default him2
  have hnrE := no_replacements_default him2
  exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, hLN, hLL, hLE⟩

private theorem read_name_part_index_eq {self self' : parse.Input} {part : Str}
    (h : parse.views.Input.read_name_part self part = .ok self') :
    self'.names = self.names ∧ self'.levels = self.levels ∧ self'.exprs = self.exprs := by
  unfold parse.views.Input.read_name_part at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  split at h
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    split at h <;> (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩)
  · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩

/-- `parse.Input.name_record` preserves `SessionIndexNestedWF` on normal return (both `Ok` and
`Err`), deriving `NoDenseReplacements` directly from the `contains_key = false` guard with no
caller premise. -/
theorem parse_input_name_record_index_nested_wf (w64 : System.Platform.numBits = 64)
    {self self' : parse.Input} {snaps : SessionIndexSnaps}
    {id pfx : ingest.Index} {part : ingest.NamePart}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hwf : SessionIndexNestedWF self snaps)
    (h : self.name_record id pfx part = .ok (r, self')) :
    SessionIndexNestedWF self' snaps ∧
    self'.levels = self.levels ∧ self'.exprs = self.exprs ∧
    (r = .Ok () → L self'.names = afterInsert self.names id) ∧
    (∀ e, r = .Err e → self'.names = self.names) := by
  rcases hwf with ⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩
  unfold parse.Input.name_record at h
  rcases bind_eq_ok h with ⟨b, hck, h⟩
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
      (fun hok => by cases hok), fun _ _ => rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases bind_eq_ok h with ⟨rp, _, h⟩
    cases rp with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
        (fun hok => by cases hok), fun _ _ => rfl⟩
    | Ok val =>
      cases part with
      | Str part1 =>
        rcases bind_eq_ok h with ⟨self1, hrm, h⟩
        rcases read_name_part_index_eq hrm with ⟨h1N, h1L, h1E⟩
        rcases bind_eq_ok h with ⟨⟨n, e⟩, _, h⟩
        rcases bind_eq_ok h with ⟨im, hins, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        rw [h1N] at hins
        obtain ⟨hwfN', hLN'⟩ := nested_undo_wf_insert w64 hwfN hins
        have hnrN' := no_replacements_insert_of_contains_key_false w64 hwfN.1 hnrN hck hins
        exact ⟨⟨hwfN', hnrN', h1L ▸ hwfL, h1L ▸ hnrL, h1E ▸ hwfE, h1E ▸ hnrE⟩,
          h1L, h1E, fun _ => hLN', fun _ herr => by cases herr⟩
      | Num i =>
        rcases bind_eq_ok h with ⟨⟨n, e⟩, _, h⟩
        rcases bind_eq_ok h with ⟨im, hins, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        obtain ⟨hwfN', hLN'⟩ := nested_undo_wf_insert w64 hwfN hins
        have hnrN' := no_replacements_insert_of_contains_key_false w64 hwfN.1 hnrN hck hins
        exact ⟨⟨hwfN', hnrN', hwfL, hnrL, hwfE, hnrE⟩,
          rfl, rfl, fun _ => hLN', fun _ herr => by cases herr⟩

/-- `parse.Input.level_record` preserves `SessionIndexNestedWF` on normal return (both `Ok` and
`Err`), deriving `NoDenseReplacements` directly from the `contains_key = false` guard with no
caller premise. -/
theorem parse_input_level_record_index_nested_wf (w64 : System.Platform.numBits = 64)
    {self self' : parse.Input} {snaps : SessionIndexSnaps}
    {id : ingest.Index} {lvl : ingest.LevelRecord}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hwf : SessionIndexNestedWF self snaps)
    (h : self.level_record id lvl = .ok (r, self')) :
    SessionIndexNestedWF self' snaps ∧
    self'.names = self.names ∧ self'.exprs = self.exprs ∧
    (r = .Ok () → L self'.levels = afterInsert self.levels id) ∧
    (∀ e, r = .Err e → self'.levels = self.levels) := by
  rcases hwf with ⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩
  unfold parse.Input.level_record at h
  rcases bind_eq_ok h with ⟨b, hck, h⟩
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
      (fun hok => by cases hok), fun _ _ => rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have finishIns : ∀ {im t'} {tNew : term.Terms},
        self.levels.insert id im = .ok t' →
        SessionIndexNestedWF { self with t := tNew, levels := t' } snaps ∧
        self.names = self.names ∧ self.exprs = self.exprs ∧
        ((core.result.Result.Ok () : core.result.Result Unit (error_ast.Error error.Diagnostic)) =
          core.result.Result.Ok () →
          L t' = afterInsert self.levels id) ∧
        (∀ e : error_ast.Error error.Diagnostic,
          (core.result.Result.Ok () : core.result.Result Unit (error_ast.Error error.Diagnostic)) =
            core.result.Result.Err e → t' = self.levels) := by
      intro _ t' _ hins
      obtain ⟨hwfL', hLL'⟩ := nested_undo_wf_insert w64 hwfL hins
      have hnrL' := no_replacements_insert_of_contains_key_false w64 hwfL.1 hnrL hck hins
      exact ⟨⟨hwfN, hnrN, hwfL', hnrL', hwfE, hnrE⟩, rfl, rfl,
        (fun _ => hLL'), fun _ herr => by cases herr⟩
    cases lvl with
    | Succ a =>
      rcases bind_eq_ok h with ⟨ra, _, h⟩
      cases ra with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
          (fun hok => by cases hok), fun _ _ => rfl⟩
      | Ok _ =>
        rcases bind_eq_ok h with ⟨⟨l, _⟩, _, h⟩
        rcases bind_eq_ok h with ⟨im, hins, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact finishIns hins
    | Param a =>
      rcases bind_eq_ok h with ⟨ra, _, h⟩
      cases ra with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
          (fun hok => by cases hok), fun _ _ => rfl⟩
      | Ok _ =>
        rcases bind_eq_ok h with ⟨⟨l, _⟩, _, h⟩
        rcases bind_eq_ok h with ⟨im, hins, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact finishIns hins
    | Max a b1 =>
      rcases bind_eq_ok h with ⟨ra, _, h⟩
      cases ra with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
          (fun hok => by cases hok), fun _ _ => rfl⟩
      | Ok _ =>
        rcases bind_eq_ok h with ⟨rb, _, h⟩
        cases rb with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
            (fun hok => by cases hok), fun _ _ => rfl⟩
        | Ok _ =>
          rcases bind_eq_ok h with ⟨⟨l, _⟩, _, h⟩
          rcases bind_eq_ok h with ⟨im, hins, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          exact finishIns hins
    | IMax a b1 =>
      rcases bind_eq_ok h with ⟨ra, _, h⟩
      cases ra with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
          (fun hok => by cases hok), fun _ _ => rfl⟩
      | Ok _ =>
        rcases bind_eq_ok h with ⟨rb, _, h⟩
        cases rb with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
            (fun hok => by cases hok), fun _ _ => rfl⟩
        | Ok _ =>
          rcases bind_eq_ok h with ⟨⟨l, _⟩, _, h⟩
          rcases bind_eq_ok h with ⟨im, hins, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          exact finishIns hins

private theorem expr_record_loop_input_eq (i : parse.Input) :
    ∀ (iter : core.slice.iter.Iter ingest.Index)
      (levels : alloc.vec.Vec Std.U32)
      (res : Sum (parse.Input × alloc.vec.Vec Std.U32)
        (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.expr_record_loop iter i levels = .ok res →
      (∀ i1 lv, res = .inl (i1, lv) → i1 = i) ∧
      (∀ r1 i1, res = .inr (r1, i1) → i1 = i ∧ ∃ e, r1 = .Err e) := by
  partial_induct parse.Input.expr_record_loop
  intro loop ih iter levels res h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨(fun _ _ hEq => by cases hEq; rfl), fun _ _ hEq => by cases hEq⟩
  | some l =>
    rcases bind_eq_ok h with ⟨rl, _, h⟩
    cases rl with
    | Err e =>
      cases Result.ok_injective h
      exact ⟨(fun _ _ hEq => by cases hEq), fun _ _ hEq => by cases hEq; exact ⟨rfl, e, rfl⟩⟩
    | Ok val =>
      rcases bind_eq_ok h with ⟨lv1, _, h⟩
      exact ih iter1 lv1 res h

/-- `parse.Input.expr_record` preserves `SessionIndexNestedWF` on normal return (both `Ok` and
`Err`), deriving `NoDenseReplacements` directly from the `contains_key = false` guard with no
caller premise. -/
theorem parse_input_expr_record_index_nested_wf (w64 : System.Platform.numBits = 64)
    {self self' : parse.Input} {snaps : SessionIndexSnaps}
    {id : ingest.Index} {expr : ingest.ExprRecord}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hwf : SessionIndexNestedWF self snaps)
    (h : self.expr_record id expr = .ok (r, self')) :
    SessionIndexNestedWF self' snaps ∧
    self'.names = self.names ∧ self'.levels = self.levels ∧
    (r = .Ok () → L self'.exprs = afterInsert self.exprs id) ∧
    (∀ e, r = .Err e → self'.exprs = self.exprs) := by
  rcases hwf with ⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩
  unfold parse.Input.expr_record at h
  rcases bind_eq_ok h with ⟨b, hck, h⟩
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
      (fun hok => by cases hok), fun _ _ => rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have finishIns : ∀ {v im} {t' : term.Terms},
        self.exprs.insert id v = .ok im →
        SessionIndexNestedWF { self with t := t', exprs := im } snaps ∧
        self.names = self.names ∧ self.levels = self.levels ∧
        ((core.result.Result.Ok () : core.result.Result Unit (error_ast.Error error.Diagnostic)) =
          core.result.Result.Ok () →
          L im = afterInsert self.exprs id) ∧
        (∀ e : error_ast.Error error.Diagnostic,
          (core.result.Result.Ok () : core.result.Result Unit (error_ast.Error error.Diagnostic)) =
            core.result.Result.Err e → im = self.exprs) := by
      intro v im _ hins
      obtain ⟨hwfE', hLE'⟩ := nested_undo_wf_insert w64 hwfE hins
      have hnrE' := no_replacements_insert_of_contains_key_false w64 hwfE.1 hnrE hck hins
      exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE', hnrE'⟩, rfl, rfl,
        (fun _ => hLE'), fun _ herr => by cases herr⟩
    cases expr with
    | BVar _ =>
      rcases bind_eq_ok h with ⟨⟨e, t⟩, _, h⟩
      rcases bind_eq_ok h with ⟨im, hins, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact finishIns hins
    | «Sort» _ =>
      rcases bind_eq_ok h with ⟨rl, _, h⟩
      cases rl with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
          (fun hok => by cases hok), fun _ _ => rfl⟩
      | Ok _ =>
        rcases bind_eq_ok h with ⟨⟨e, t⟩, _, h⟩
        rcases bind_eq_ok h with ⟨im, hins, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact finishIns hins
    | Const _ _ =>
      rcases bind_eq_ok h with ⟨rn, _, h⟩
      cases rn with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
          (fun hok => by cases hok), fun _ _ => rfl⟩
      | Ok _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨s, hs, h⟩
        obtain ⟨hinl, hinr⟩ := expr_record_loop_input_eq self _ _ _ hs
        cases s with
        | inr p =>
          cases Result.ok_injective h
          obtain ⟨hEq, e, hrEq⟩ := hinr r self' rfl
          subst hEq; subst hrEq
          exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
            (fun hok => by cases hok), fun _ _ => rfl⟩
        | inl p =>
          rcases p with ⟨i1, levels1⟩
          have hi1 : i1 = self := hinl i1 levels1 rfl
          rcases bind_eq_ok h with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨⟨e, t⟩, _, h2⟩
          rcases bind_eq_ok h2 with ⟨im, hins, h3⟩
          rcases Prod.mk.inj (Result.ok_injective h3) with ⟨rfl, rfl⟩
          subst hi1
          exact finishIns hins
    | App _ _ =>
      rcases bind_eq_ok h with ⟨rf, _, h⟩
      cases rf with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
          (fun hok => by cases hok), fun _ _ => rfl⟩
      | Ok _ =>
        rcases bind_eq_ok h with ⟨ra, _, h⟩
        cases ra with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
            (fun hok => by cases hok), fun _ _ => rfl⟩
        | Ok _ =>
          rcases bind_eq_ok h with ⟨⟨e, t⟩, _, h⟩
          rcases bind_eq_ok h with ⟨im, hins, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          exact finishIns hins
    | Binder _ lambda _ _ =>
      rcases bind_eq_ok h with ⟨rn, _, h⟩
      cases rn with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
          (fun hok => by cases hok), fun _ _ => rfl⟩
      | Ok _ =>
        rcases bind_eq_ok h with ⟨rd, _, h⟩
        cases rd with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
            (fun hok => by cases hok), fun _ _ => rfl⟩
        | Ok _ =>
          rcases bind_eq_ok h with ⟨rb, _, h⟩
          cases rb with
          | Err _ =>
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
            exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
              (fun hok => by cases hok), fun _ _ => rfl⟩
          | Ok _ =>
            cases lambda <;> (
              rcases bind_eq_ok h with ⟨⟨e, t⟩, _, h⟩
              rcases bind_eq_ok h with ⟨im, hins, h⟩
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
              exact finishIns hins)
    | Let _ _ _ _ =>
      rcases bind_eq_ok h with ⟨rn, _, h⟩
      cases rn with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
          (fun hok => by cases hok), fun _ _ => rfl⟩
      | Ok _ =>
        rcases bind_eq_ok h with ⟨rt, _, h⟩
        cases rt with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
            (fun hok => by cases hok), fun _ _ => rfl⟩
        | Ok _ =>
          rcases bind_eq_ok h with ⟨rv, _, h⟩
          cases rv with
          | Err _ =>
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
            exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
              (fun hok => by cases hok), fun _ _ => rfl⟩
          | Ok _ =>
            rcases bind_eq_ok h with ⟨rb, _, h⟩
            cases rb with
            | Err _ =>
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
              exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
                (fun hok => by cases hok), fun _ _ => rfl⟩
            | Ok _ =>
              rcases bind_eq_ok h with ⟨⟨e, t⟩, _, h⟩
              rcases bind_eq_ok h with ⟨im, hins, h⟩
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
              exact finishIns hins
    | Proj _ _ _ =>
      rcases bind_eq_ok h with ⟨rn, _, h⟩
      cases rn with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
          (fun hok => by cases hok), fun _ _ => rfl⟩
      | Ok _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨re, _, h⟩
        cases re with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
            (fun hok => by cases hok), fun _ _ => rfl⟩
        | Ok _ =>
          rcases bind_eq_ok h with ⟨⟨e, t⟩, _, h⟩
          rcases bind_eq_ok h with ⟨im, hins, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          exact finishIns hins
    | Nat _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨e, t⟩, _, h⟩
      rcases bind_eq_ok h with ⟨im, hins, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact finishIns hins
    | Str _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨e, t⟩, _, h⟩
      rcases bind_eq_ok h with ⟨im, hins, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact finishIns hins
    | MData _ =>
      rcases bind_eq_ok h with ⟨re, _, h⟩
      cases re with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩, rfl, rfl,
          (fun hok => by cases hok), fun _ _ => rfl⟩
      | Ok val =>
        rcases bind_eq_ok h with ⟨im, hins, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        obtain ⟨hwfE', hLE'⟩ := nested_undo_wf_insert w64 hwfE hins
        have hnrE' := no_replacements_insert_of_contains_key_false w64 hwfE.1 hnrE hck hins
        exact ⟨⟨hwfN, hnrN, hwfL, hnrL, hwfE', hnrE'⟩, rfl, rfl,
          fun _ => hLE', fun _ herr => by cases herr⟩

/-- `parse.Input.commit_term` preserves `SessionIndexNestedWF` on normal return for all records. -/
theorem parse_input_commit_term_index_nested_wf (w64 : System.Platform.numBits = 64)
    {self self' : parse.Input} {snaps : SessionIndexSnaps} {rec : ingest.Record}
    {r : core.result.Result (Option json.Value) (error_ast.Error error.Diagnostic)}
    (hwf : SessionIndexNestedWF self snaps)
    (h : self.commit_term rec = .ok (r, self')) :
    SessionIndexNestedWF self' snaps := by
  unfold parse.Input.commit_term at h
  cases rec with
  | Name id pfx part =>
    rcases bind_eq_ok h with ⟨⟨r1, s1⟩, hnr, h⟩
    cases r1 with
    | Ok _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact (parse_input_name_record_index_nested_wf w64 hwf hnr).1
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact (parse_input_name_record_index_nested_wf w64 hwf hnr).1
  | Level id lvl =>
    rcases bind_eq_ok h with ⟨⟨r1, s1⟩, hlr, h⟩
    cases r1 with
    | Ok _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact (parse_input_level_record_index_nested_wf w64 hwf hlr).1
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact (parse_input_level_record_index_nested_wf w64 hwf hlr).1
  | Expr id expr =>
    rcases bind_eq_ok h with ⟨⟨r1, s1⟩, her, h⟩
    cases r1 with
    | Ok _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact (parse_input_expr_record_index_nested_wf w64 hwf her).1
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact (parse_input_expr_record_index_nested_wf w64 hwf her).1
  | Other v =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact hwf

/-! ## Section 4: Session Transaction Nested Checkpoint, Commit, and Rollback -/

/-- Equality of all three index maps (`names`, `levels`, `exprs`) between two session states. -/
def IndexMapsEq (a b : parse.Input) : Prop :=
  a.names = b.names ∧ a.levels = b.levels ∧ a.exprs = b.exprs

private theorem indexMapsEq_trans {a b c : parse.Input}
    (h1 : IndexMapsEq a b) (h2 : IndexMapsEq b c) : IndexMapsEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

private theorem sessionIndexNestedWF_of_eq {a b : parse.Input} {snaps : SessionIndexSnaps}
    (hwf : SessionIndexNestedWF a snaps) (heq : IndexMapsEq a b) :
    SessionIndexNestedWF b snaps := by
  unfold SessionIndexNestedWF at hwf ⊢
  rw [← heq.1, ← heq.2.1, ← heq.2.2]
  exact hwf

private theorem if_eq_ok_sir {A : Type} {P : Prop} [Decidable P] {t e : Result A} {x : A}
    (h : (if P then t else e) = .ok x) : (P ∧ t = .ok x) ∨ (¬ P ∧ e = .ok x) := by
  by_cases hP : P
  · exact Or.inl ⟨hP, by simpa [hP] using h⟩
  · exact Or.inr ⟨hP, by simpa [hP] using h⟩

private theorem pooled_store_indexMapsEq {self self' : parse.Input} {store : nbe.Store}
    (h : parse.Input.pooled_store self = .ok (store, self')) : IndexMapsEq self self' := by
  unfold parse.Input.pooled_store at h
  rcases bind_eq_ok h with ⟨⟨o, _⟩, _, h⟩
  cases o with
  | none =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  | some _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact ⟨rfl, rfl, rfl⟩

private theorem join_abandoned_loop_indexMapsEq :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (self self' : parse.Input),
      parse.Input.join_abandoned_loop iter self = .ok self' → IndexMapsEq self self' := by
  partial_induct parse.Input.join_abandoned_loop
  intro loop ih iter self self' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
  | some _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, store, _, _, _⟩, _, h1⟩
    cases store with
    | none =>
      have hrec := ih iter1 _ self' h1
      exact indexMapsEq_trans ⟨rfl, rfl, rfl⟩ hrec
    | some _ =>
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      have hrec := ih iter1 _ self' h1
      exact indexMapsEq_trans ⟨rfl, rfl, rfl⟩ hrec

private theorem join_abandoned_indexMapsEq {self self' : parse.Input}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    (h : parse.Input.join_abandoned self dispatched = .ok self') : IndexMapsEq self self' := by
  unfold parse.Input.join_abandoned at h
  rcases bind_eq_ok h with ⟨iter, _, h⟩
  exact join_abandoned_loop_indexMapsEq iter self self' h

private theorem dispatch_loop_indexMapsEq {T0 : Type}
    (inst : core.ops.function.FnMut T0 (Std.Usize × term.Terms × nbe.Store) parse.Work) :
    ∀ (iter : core.ops.range.Range Std.Usize) (self : parse.Input) (work : T0)
      (dispatched : alloc.vec.Vec parse.Dispatched)
      (r : core.result.Result (alloc.vec.Vec parse.Dispatched) String)
      (self' : parse.Input),
      parse.Input.dispatch_loop inst iter self work dispatched = .ok (r, self') →
      IndexMapsEq self self' := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih iter self work dispatched r self' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  | some _ =>
    rcases bind_eq_ok h with ⟨⟨⟨_, _⟩, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, self1⟩, hps, h⟩
    have hpsF := pooled_store_indexMapsEq hps
    have hf1 : IndexMapsEq self self1 := indexMapsEq_trans ⟨rfl, rfl, rfl⟩ hpsF
    rcases bind_eq_ok h with ⟨⟨_, work1⟩, _, h⟩
    rcases bind_eq_ok h with ⟨res, _, h⟩
    cases res with
    | Ok _ =>
      rcases bind_eq_ok h with ⟨dispatched1, _, h⟩
      exact indexMapsEq_trans hf1 (ih iter1 self1 work1 dispatched1 r self' h)
    | Err _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨self2, hj, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      have hjF := join_abandoned_indexMapsEq hj
      exact indexMapsEq_trans hf1 (indexMapsEq_trans ⟨rfl, rfl, rfl⟩ hjF)

private theorem dispatch_indexMapsEq {T0 : Type}
    {inst : core.ops.function.FnMut T0 (Std.Usize × term.Terms × nbe.Store) parse.Work}
    {self self' : parse.Input} {workers : Std.Usize} {work : T0}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched) String}
    (h : parse.Input.dispatch inst self workers work = .ok (r, self')) :
    IndexMapsEq self self' := by
  unfold parse.Input.dispatch at h
  exact dispatch_loop_indexMapsEq inst _ self work _ r self' h

private theorem release_batch_indexMapsEq {self self' : parse.Input} {batch : parse.Batch}
    (h : parse.Input.release_batch self batch = .ok self') : IndexMapsEq self self' := by
  unfold parse.Input.release_batch at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩

private theorem dispatch_batch_indexMapsEq {self self' : parse.Input}
    {p : Std.Usize × Std.Usize} {use_ns_lex : Bool}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched × parse.Batch)
      (error_ast.Error error.Diagnostic)}
    (h : parse.Input.dispatch_batch self p use_ns_lex = .ok (r, self')) :
    IndexMapsEq self self' := by
  unfold parse.Input.dispatch_batch at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨⟨_, _⟩, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨self1, dispatched⟩, hdisp, h⟩
  have hf1 : IndexMapsEq self self1 := by
    split at hdisp
    · rcases bind_eq_ok hdisp with ⟨⟨_, self2⟩, hd, hdisp⟩
      rcases Prod.mk.inj (Result.ok_injective hdisp) with ⟨rfl, -⟩
      have hdF := dispatch_indexMapsEq hd
      exact indexMapsEq_trans ⟨rfl, rfl, rfl⟩ hdF
    · rcases bind_eq_ok hdisp with ⟨_, _, hdisp⟩
      rcases bind_eq_ok hdisp with ⟨_, _, hdisp⟩
      rcases bind_eq_ok hdisp with ⟨_, _, hdisp⟩
      rcases bind_eq_ok hdisp with ⟨⟨_, self2⟩, hd, hdisp⟩
      rcases Prod.mk.inj (Result.ok_injective hdisp) with ⟨rfl, -⟩
      have hdF := dispatch_indexMapsEq hd
      exact indexMapsEq_trans ⟨rfl, rfl, rfl⟩ hdF
  cases dispatched with
  | Ok _ => rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hf1
  | Err _ =>
    rcases bind_eq_ok h with ⟨self2, hrel, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact indexMapsEq_trans hf1 (release_batch_indexMapsEq hrel)

private theorem settle_batch_loop_indexMapsEq (b : parse.Batch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched)
      (self : parse.Input)
      (seen : alloc.vec.Vec Bool) (cc : Std.Usize) (okB : Bool)
      (earl pan : Option (Std.Usize × error_ast.Error error.Diagnostic))
      (self' : parse.Input) (seen' : alloc.vec.Vec Bool) (cc' : Std.Usize) (okB' : Bool)
      (earl' pan' : Option (Std.Usize × error_ast.Error error.Diagnostic)),
      parse.Input.settle_batch_loop iter self b seen cc okB earl pan =
        .ok (self', seen', cc', okB', earl', pan') →
      IndexMapsEq self self' := by
  partial_induct parse.Input.settle_batch_loop
  intro loop ih iter self seen cc okB earl pan self' seen' cc' okB' earl' pan' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, -⟩; exact ⟨rfl, rfl, rfl⟩
  | some _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _, _, _, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨o1, _⟩, _, h1⟩
    cases o1 with
    | none =>
      have hrec := ih iter1 _ _ cc false _ _ self' seen' cc' okB' earl' pan' h1
      exact indexMapsEq_trans ⟨rfl, rfl, rfl⟩ hrec
    | some _ =>
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      have hrec := ih iter1 _ _ _ okB _ _ self' seen' cc' okB' earl' pan' h1
      exact indexMapsEq_trans ⟨rfl, rfl, rfl⟩ hrec

private theorem recheck_indexMapsEq {self self' : parse.Input} {batch : parse.Batch}
    {seen : Slice Bool} {before : Std.Usize}
    {o : Option (error_ast.Error error.Diagnostic)}
    (h : parse.Input.recheck self batch seen before = .ok (o, self')) : IndexMapsEq self self' := by
  unfold parse.Input.recheck at h
  rcases bind_eq_ok h with ⟨⟨⟨_, _⟩, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, self1⟩, hps, h⟩
  have hpsF := pooled_store_indexMapsEq hps
  have hf1 : IndexMapsEq self self1 := indexMapsEq_trans ⟨rfl, rfl, rfl⟩ hpsF
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨res, _⟩, _, h⟩
  cases res with
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hf1
  | Err _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hf1

private theorem settle_batch_indexMapsEq {self self' : parse.Input}
    {dispatched : alloc.vec.Vec parse.Dispatched} {batch : parse.Batch}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.settle_batch self dispatched batch = .ok (r, self')) :
    IndexMapsEq self self' := by
  unfold parse.Input.settle_batch at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨self1, seen1, cc1, ok1, earl, pan⟩, hloop, h1⟩
  have hf1 := settle_batch_loop_indexMapsEq batch _ self _ _ _ _ _ _ _ _ _ _ _ hloop
  have finish : ∀ (s : parse.Input) (hr : IndexMapsEq self1 s)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      (do
        let self2 ← parse.Input.release_batch s batch
        let (r0, c) ←
          core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1
            res self2.t
        Result.ok (r0, { self2 with t := c })) = .ok (r, self') →
      IndexMapsEq self self' := by
    intro s hr _ hf
    rcases bind_eq_ok hf with ⟨self2, hrel, hf⟩
    rcases bind_eq_ok hf with ⟨⟨_, _⟩, _, hf⟩
    rcases Prod.mk.inj (Result.ok_injective hf) with ⟨-, rfl⟩
    have hrelF := release_batch_indexMapsEq hrel
    exact indexMapsEq_trans hf1 (indexMapsEq_trans hr (indexMapsEq_trans hrelF ⟨rfl, rfl, rfl⟩))
  cases pan with
  | some _ =>
    exact finish self1 ⟨rfl, rfl, rfl⟩ _ h1
  | none =>
    cases earl with
    | none =>
      cases ok1 with
      | true =>
        rcases if_eq_ok_sir h1 with ⟨_, h1⟩ | ⟨_, h1⟩
        · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          rcases bind_eq_ok h1 with ⟨⟨_, _⟩, _, h1⟩
          rcases if_eq_ok_sir h1 with ⟨_, h1⟩ | ⟨_, h1⟩
          · exact finish self1 ⟨rfl, rfl, rfl⟩ _ h1
          · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
            exact finish self1 ⟨rfl, rfl, rfl⟩ _ h1
        · rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          exact finish self1 ⟨rfl, rfl, rfl⟩ _ h1
      | false =>
        rcases bind_eq_ok h1 with ⟨_, _, h1⟩
        exact finish self1 ⟨rfl, rfl, rfl⟩ _ h1
    | some p =>
      rcases p with ⟨err_idx, err⟩
      rcases if_eq_ok_sir h1 with ⟨_, h1⟩ | ⟨_, h1⟩
      · rcases if_eq_ok_sir h1 with ⟨_, h1⟩ | ⟨_, h1⟩
        · rcases bind_eq_ok h1 with ⟨⟨_, self2⟩, hrc, h1⟩
          rcases bind_eq_ok h1 with ⟨_, _, h1⟩
          exact finish self2 (recheck_indexMapsEq hrc) _ h1
        · exact finish self1 ⟨rfl, rfl, rfl⟩ _ h1
      · exact finish self1 ⟨rfl, rfl, rfl⟩ _ h1

private theorem check_queued_with_order_indexMapsEq {self self' : parse.Input}
    {budget : Std.Usize × Std.Usize} {use_ns_lex : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_queued_with_order self budget use_ns_lex = .ok (r, self')) :
    IndexMapsEq self self' := by
  unfold parse.Input.check_queued_with_order at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  split at h
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  · unfold parse.Input.guarded at h
    rcases bind_eq_ok h with ⟨⟨_, self1a⟩, hcall, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    unfold parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic
      parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic.call_once at hcall
    dsimp only at hcall
    rcases bind_eq_ok hcall with ⟨⟨rd, self2⟩, hdb, hcall⟩
    have hdbF := dispatch_batch_indexMapsEq hdb
    have hf2 : IndexMapsEq self self2 := indexMapsEq_trans ⟨rfl, rfl, rfl⟩ hdbF
    cases rd with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective hcall) with ⟨-, rfl⟩
      exact indexMapsEq_trans hf2 ⟨rfl, rfl, rfl⟩
    | Ok _ =>
      have hsbF := settle_batch_indexMapsEq hcall
      exact indexMapsEq_trans hf2 (indexMapsEq_trans hsbF ⟨rfl, rfl, rfl⟩)

private theorem flush_indexMapsEq {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.flush self = .ok (r, self')) : IndexMapsEq self self' := by
  unfold parse.Input.flush parse.Input.flush_with_order at h
  rcases bind_eq_ok h with ⟨rt, _, h⟩
  cases rt with
  | Err _ => rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hcq, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    have hf1 : IndexMapsEq self self1 := check_queued_with_order_indexMapsEq hcq
    unfold parse.transaction.Input.transaction_result at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    split at h <;> (rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hf1)

private theorem clear_dependencies_indexMapsEq {self self' : parse.Input}
    (h : parse.Input.clear_dependencies self = .ok self') : IndexMapsEq self self' := by
  unfold parse.Input.clear_dependencies at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩

private theorem refresh_context_indexMapsEq {self self' : parse.Input} {force : Bool}
    (h : parse.views.Input.refresh_context self force = .ok self') : IndexMapsEq self self' := by
  unfold parse.views.Input.refresh_context at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  split at h
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    split at h
    · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩

private theorem restore_partial_definitions_indexMapsEq {self self' : parse.Input}
    (h : parse.views.Input.restore_partial_definitions self = .ok self') :
    IndexMapsEq self self' := by
  unfold parse.views.Input.restore_partial_definitions at h
  rcases bind_eq_ok h with ⟨b, _, h⟩
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at h
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    unfold parse.transaction.Input.clear_checking_stores_for_mask at h
    have hrc := refresh_context_indexMapsEq h
    exact indexMapsEq_trans ⟨rfl, rfl, rfl⟩ hrc

/-- `parse.transaction.Input.checkpoint_after_flush` pushes a snapshot onto all three index-map
stacks on `Ok cp` and leaves `SessionIndexNestedWF` unchanged on `Err`. -/
theorem parse_transaction_checkpoint_after_flush_index_nested_wf
    {self self' : parse.Input} {snaps : SessionIndexSnaps} {owner : Option Std.U64}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    (hwf : SessionIndexNestedWF self snaps)
    (h : parse.transaction.Input.checkpoint_after_flush self owner = .ok (r, self')) :
    (∀ cp, r = .Ok cp →
      SessionIndexNestedWF self'
        ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
         snaps.levels ++ [(L self.levels, logicalGet self.levels)],
         snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩) ∧
    (∀ e, r = .Err e → IndexMapsEq self self' ∧ SessionIndexNestedWF self' snaps) := by
  rcases hwf with ⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩
  unfold parse.transaction.Input.checkpoint_after_flush at h
  rcases bind_eq_ok h with ⟨ro, _, h⟩
  cases ro with
  | Err _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨(fun _ hok => by cases hok), fun _ _ => ⟨⟨rfl, rfl, rfl⟩, hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨r1, _⟩, _, h⟩
    cases r1 with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨(fun _ hok => by cases hok), fun _ _ => ⟨⟨rfl, rfl, rfl⟩, hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩⟩
    | Ok _ =>
      rcases bind_eq_ok h with ⟨im, himB, h⟩
      rcases bind_eq_ok h with ⟨im1, him1B, h⟩
      rcases bind_eq_ok h with ⟨im2, him2B, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨fun _ _ =>
        ⟨nested_undo_wf_begin hwfN himB, no_replacements_begin hnrN himB,
         nested_undo_wf_begin hwfL him1B, no_replacements_begin hnrL him1B,
         nested_undo_wf_begin hwfE him2B, no_replacements_begin hnrE him2B⟩,
        fun _ herr => by cases herr⟩

/-- `parse.transaction.Input.checkpoint` pushes a snapshot onto all three index-map stacks on
`Ok cp` and leaves `SessionIndexNestedWF` unchanged on `Err`. -/
theorem parse_transaction_checkpoint_index_nested_wf
    {self self' : parse.Input} {snaps : SessionIndexSnaps}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    (hwf : SessionIndexNestedWF self snaps)
    (h : parse.transaction.Input.checkpoint self = .ok (r, self')) :
    (∀ cp, r = .Ok cp →
      SessionIndexNestedWF self'
        ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
         snaps.levels ++ [(L self.levels, logicalGet self.levels)],
         snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩) ∧
    (∀ e, r = .Err e → IndexMapsEq self self' ∧ SessionIndexNestedWF self' snaps) := by
  unfold parse.transaction.Input.checkpoint at h
  rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hfl, h⟩
  have hf1 := flush_indexMapsEq hfl
  have hwf1 := sessionIndexNestedWF_of_eq hwf hf1
  cases r1 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨(fun _ hok => by cases hok), fun _ _ => ⟨hf1, hwf1⟩⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    obtain ⟨hok, herr⟩ := parse_transaction_checkpoint_after_flush_index_nested_wf hwf1 h
    refine ⟨fun cp hr => ?_, fun e hr => ?_⟩
    · have h1 := hok cp hr
      rwa [← hf1.1, ← hf1.2.1, ← hf1.2.2] at h1
    · obtain ⟨hf2, hwf2⟩ := herr e hr
      exact ⟨indexMapsEq_trans hf1 hf2, hwf2⟩

/-- `parse.IndexMap.begin` preserves `logicalGet` identically (only updating `undo`). -/
theorem logicalGet_begin {m m' : parse.IndexMap} (h : m.begin = .ok m') :
    logicalGet m' = logicalGet m := by
  have hfields : m'.identity = m.identity ∧ m'.dense = m.dense ∧ m'.sparse = m.sparse := by
    unfold parse.IndexMap.begin at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    cases hu : m.undo with
    | none =>
      rw [hu] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
    | some _ =>
      rw [hu] at h
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
  funext idx
  cases idx with
  | Big k => simp [logicalGet, hfields.2.2]
  | Small n =>
    unfold logicalGet L slot
    rw [hfields.1, hfields.2.1, hfields.2.2]

private theorem checkpoint_after_flush_names_logicalGet_eq
    {self self' : parse.Input} {owner : Option Std.U64}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    (h : parse.transaction.Input.checkpoint_after_flush self owner = .ok (r, self')) :
    logicalGet self'.names = logicalGet self.names := by
  unfold parse.transaction.Input.checkpoint_after_flush at h
  rcases bind_eq_ok h with ⟨ro, _, h⟩
  cases ro with
  | Err _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨r1, _⟩, _, h⟩
    cases r1 with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
    | Ok _ =>
      rcases bind_eq_ok h with ⟨im, himB, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact logicalGet_begin himB

/-- `parse.transaction.Input.checkpoint_after_flush` derives the saved pre-checkpoint value bound
`∀ idx v, logicalGet self.names idx = some v → v.val < cp.names.val` on `r = .Ok cp` from
`w64`, `SessionCoreWF`, both `SessionArenaFlatOK` hypotheses, and `SessionIndexNestedWF`,
using the post-state `SessionCoreWF`, post-state `Bounded self'.names`,
`cp.names.val = sessionArenaLen self'.env.names`, and invariance of `logicalGet` across `begin`
(with no assumed `cp` alignment). -/
theorem parse_transaction_checkpoint_after_flush_saved_bound (w64 : System.Platform.numBits = 64)
    {self self' : parse.Input} {snaps : SessionIndexSnaps} {owner : Option Std.U64}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    (hcore : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hidx : SessionIndexNestedWF self snaps)
    (h : parse.transaction.Input.checkpoint_after_flush self owner = .ok (r, self')) :
    ∀ cp, r = .Ok cp →
      SessionIndexNestedWF self'
        ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
         snaps.levels ++ [(L self.levels, logicalGet self.levels)],
         snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩ ∧
      ∀ idx v, logicalGet self.names idx = some v → v.val < cp.names.val := by
  intro cp hok
  obtain ⟨hcore', _, _, _, _, hcpPost⟩ :=
    parse_transaction_checkpoint_after_flush_session_wf w64 hcore hfn hfk h
  have hcpLen := (hcpPost cp hok).1
  have hidx' := (parse_transaction_checkpoint_after_flush_index_nested_wf hidx h).1 cp hok
  have hlogEq := checkpoint_after_flush_names_logicalGet_eq h
  have hvalBnd : SessionIndexMapValuesBounded self'.names cp.names.val := by
    rw [hcpLen]; exact hcore'.2.2.2.2.2.1
  have hpostBnd := (sessionIndexMapValuesBounded_iff_logicalGet w64 hidx'.1.1).mp hvalBnd
  refine ⟨hidx', fun idx v hv => ?_⟩
  exact hpostBnd idx v ((congrFun hlogEq idx).trans hv)

/-- `parse.transaction.Input.checkpoint` derives the saved pre-checkpoint value bound
`∀ idx v, logicalGet self.names idx = some v → v.val < cp.names.val` on `r = .Ok cp` from
`w64`, `SessionCoreWF`, both `SessionArenaFlatOK` hypotheses, and `SessionIndexNestedWF`,
using `flush` invariance of `names`, `checkpoint_after_flush` invariance of `logicalGet`,
post-state `SessionCoreWF`, post-state `Bounded self'.names`, and
`cp.names.val = sessionArenaLen self'.env.names` (with no assumed `cp` alignment). -/
theorem parse_transaction_checkpoint_saved_bound (w64 : System.Platform.numBits = 64)
    {self self' : parse.Input} {snaps : SessionIndexSnaps}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    (hcore : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hidx : SessionIndexNestedWF self snaps)
    (h : parse.transaction.Input.checkpoint self = .ok (r, self')) :
    ∀ cp, r = .Ok cp →
      SessionIndexNestedWF self'
        ⟨snaps.names ++ [(L self.names, logicalGet self.names)],
         snaps.levels ++ [(L self.levels, logicalGet self.levels)],
         snaps.exprs ++ [(L self.exprs, logicalGet self.exprs)]⟩ ∧
      ∀ idx v, logicalGet self.names idx = some v → v.val < cp.names.val := by
  intro cp hok
  obtain ⟨hcore', _, _, _, _, hcpPost⟩ :=
    parse_transaction_checkpoint_session_wf w64 hcore hfn hfk h
  have hcpLen := (hcpPost cp hok).1
  have hidx' := (parse_transaction_checkpoint_index_nested_wf hidx h).1 cp hok
  have hlogEq : logicalGet self'.names = logicalGet self.names := by
    unfold parse.transaction.Input.checkpoint at h
    rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hfl, h⟩
    have hf1 := flush_indexMapsEq hfl
    cases r1 with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, -⟩
      cases hok
    | Ok _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rw [checkpoint_after_flush_names_logicalGet_eq h, ← hf1.1]
  have hvalBnd : SessionIndexMapValuesBounded self'.names cp.names.val := by
    rw [hcpLen]; exact hcore'.2.2.2.2.2.1
  have hpostBnd := (sessionIndexMapValuesBounded_iff_logicalGet w64 hidx'.1.1).mp hvalBnd
  refine ⟨hidx', fun idx v hv => ?_⟩
  exact hpostBnd idx v ((congrFun hlogEq idx).trans hv)

/-- `parse.transaction.Input.commit_checkpoint` pops the innermost snapshot from all three index
maps on `Ok ()` (preserving all outer snapshots and `NoDenseReplacements`) and leaves the stacks
unchanged on `Err`. -/
theorem parse_transaction_commit_checkpoint_index_nested_wf
    {self self' : parse.Input} {cp : parse.transaction.Checkpoint}
    {snapsN snapsL snapsE : List (Nat × (ingest.Index → Option Std.U32))}
    {topN topL topE : Nat × (ingest.Index → Option Std.U32)}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hwf : SessionIndexNestedWF self
      ⟨snapsN ++ [topN], snapsL ++ [topL], snapsE ++ [topE]⟩)
    (h : parse.transaction.Input.commit_checkpoint self cp = .ok (r, self')) :
    (r = .Ok () →
      SessionIndexNestedWF self' ⟨snapsN, snapsL, snapsE⟩ ∧
      L self'.names = L self.names ∧ logicalGet self'.names = logicalGet self.names ∧
      L self'.levels = L self.levels ∧ logicalGet self'.levels = logicalGet self.levels ∧
      L self'.exprs = L self.exprs ∧ logicalGet self'.exprs = logicalGet self.exprs) ∧
    (∀ e, r = .Err e →
      IndexMapsEq self self' ∧
      SessionIndexNestedWF self' ⟨snapsN ++ [topN], snapsL ++ [topL], snapsE ++ [topE]⟩) := by
  unfold parse.transaction.Input.commit_checkpoint at h
  rcases bind_eq_ok h with ⟨ro, _, h⟩
  cases ro with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨(fun hok => by cases hok), fun _ _ => ⟨⟨rfl, rfl, rfl⟩, hwf⟩⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨self0, _⟩, hho, h⟩
    have hself0 : self0 = self := by
      split at hho <;> exact (Prod.mk.inj (Result.ok_injective hho)).1.symm
    subst self0
    rcases bind_eq_ok h with ⟨s, hs, h⟩
    cases s with
    | inr p =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      have hp : p.2 = self ∧ ∃ e, p.1 = .Err e := by
        split at hs
        · rcases bind_eq_ok hs with ⟨_, _, hs⟩
          split at hs
          · rcases bind_eq_ok hs with ⟨e, _, hs⟩
            cases Sum.inr.inj (Result.ok_injective hs); exact ⟨rfl, e, rfl⟩
          · cases Result.ok_injective hs
        · cases Result.ok_injective hs
      rcases hp with ⟨hp2, e, hp1⟩
      rw [hp1, hp2]
      exact ⟨(fun hok => by cases hok), fun _ _ => ⟨⟨rfl, rfl, rfl⟩, hwf⟩⟩
    | inl _ =>
      rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hfl, h⟩
      have hf1 := flush_indexMapsEq hfl
      have hwf1 := sessionIndexNestedWF_of_eq hwf hf1
      cases r1 with
      | Err _ =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨(fun hok => by cases hok), fun _ _ => ⟨hf1, hwf1⟩⟩
      | Ok _ =>
        rcases bind_eq_ok h with ⟨self2, hself2, h⟩
        have hf2 : IndexMapsEq self1 self2 := by
          split at hself2
          · exact restore_partial_definitions_indexMapsEq hself2
          · cases Result.ok_injective hself2; exact ⟨rfl, rfl, rfl⟩
        have hf12 := indexMapsEq_trans hf1 hf2
        rcases sessionIndexNestedWF_of_eq hwf hf12 with ⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩
        rcases bind_eq_ok h with ⟨e, _, h⟩
        rcases bind_eq_ok h with ⟨im, himC, h⟩
        rcases bind_eq_ok h with ⟨im1, him1C, h⟩
        rcases bind_eq_ok h with ⟨im2, him2C, h⟩
        rcases bind_eq_ok h with ⟨mv, _, h⟩
        rcases bind_eq_ok h with ⟨self3, hself3, h⟩
        have hf3 : IndexMapsEq { self2 with env := e, names := im, levels := im1, exprs := im2, views := mv } self3 := by
          split at hself3
          · rcases bind_eq_ok hself3 with ⟨self4, hcd, hself3⟩
            exact indexMapsEq_trans (clear_dependencies_indexMapsEq hcd) (refresh_context_indexMapsEq hself3)
          · cases Result.ok_injective hself3; exact ⟨rfl, rfl, rfl⟩
        have hfEnd : IndexMapsEq self3 self' ∧ r = .Ok () := by
          dsimp only at h
          split at h
          · rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
            exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
          · rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
            exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        rcases hfEnd with ⟨hf4, hrOk⟩
        subst hrOk
        have hfOut := indexMapsEq_trans hf3 hf4
        obtain ⟨hwfN', hLN', hlogN'⟩ := nested_undo_wf_commit hwfN himC
        obtain ⟨hwfL', hLL', hlogL'⟩ := nested_undo_wf_commit hwfL him1C
        obtain ⟨hwfE', hLE', hlogE'⟩ := nested_undo_wf_commit hwfE him2C
        have hnrN' := no_replacements_commit hnrN himC
        have hnrL' := no_replacements_commit hnrL him1C
        have hnrE' := no_replacements_commit hnrE him2C
        refine ⟨fun _ => ?_, fun _ herr => by cases herr⟩
        refine ⟨sessionIndexNestedWF_of_eq ⟨hwfN', hnrN', hwfL', hnrL', hwfE', hnrE'⟩ hfOut,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← hfOut.1, hLN', ← hf12.1]
        · rw [← hfOut.1, hlogN', ← hf12.1]
        · rw [← hfOut.2.1, hLL', ← hf12.2.1]
        · rw [← hfOut.2.1, hlogL', ← hf12.2.1]
        · rw [← hfOut.2.2, hLE', ← hf12.2.2]
        · rw [← hfOut.2.2, hlogE', ← hf12.2.2]

/-- `parse.transaction.Input.rollback` pops the innermost snapshot from all three index maps on
`Ok ()`, restores exact `L` and `logicalGet` on `names`, `levels`, and `exprs` to their saved
snapshots, and preserves `SessionIndexNestedWF` on all remaining outer checkpoints (while leaving
state unchanged on `Err`). -/
theorem parse_transaction_rollback_index_nested_wf (w64 : System.Platform.numBits = 64)
    {self self' : parse.Input} {cp : parse.transaction.Checkpoint}
    {snapsN snapsL snapsE : List (Nat × (ingest.Index → Option Std.U32))}
    {savedLenN savedLenL savedLenE : Nat}
    {savedMapN savedMapL savedMapE : ingest.Index → Option Std.U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hwf : SessionIndexNestedWF self
      ⟨snapsN ++ [(savedLenN, savedMapN)],
       snapsL ++ [(savedLenL, savedMapL)],
       snapsE ++ [(savedLenE, savedMapE)]⟩)
    (h : parse.transaction.Input.rollback self cp = .ok (r, self')) :
    (r = .Ok () →
      SessionIndexNestedWF self' ⟨snapsN, snapsL, snapsE⟩ ∧
      L self'.names = savedLenN ∧ logicalGet self'.names = savedMapN ∧
      L self'.levels = savedLenL ∧ logicalGet self'.levels = savedMapL ∧
      L self'.exprs = savedLenE ∧ logicalGet self'.exprs = savedMapE) ∧
    (∀ e, r = .Err e → self' = self) := by
  rcases hwf with ⟨hwfN, hnrN, hwfL, hnrL, hwfE, hnrE⟩
  unfold parse.transaction.Input.rollback at h
  rcases bind_eq_ok h with ⟨ro, _, h⟩
  cases ro with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨(fun hok => by cases hok), fun _ _ => rfl⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨self1, hccs, h⟩
    have hf1 : IndexMapsEq self self1 := by
      unfold parse.transaction.Input.clear_checking_stores at hccs
      rcases bind_eq_ok hccs with ⟨_, _, hccs⟩
      rcases bind_eq_ok hccs with ⟨_, _, hccs⟩
      cases Result.ok_injective hccs; exact ⟨rfl, rfl, rfl⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨self2, hff, h⟩
    have hf2 : IndexMapsEq self self2 := by
      unfold declaration.identical.Input.forget_fingerprints at hff
      rcases bind_eq_ok hff with ⟨_, _, hff⟩
      cases Result.ok_injective hff; exact hf1
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨im, himR, h⟩
    rcases bind_eq_ok h with ⟨im1, him1R, h⟩
    rcases bind_eq_ok h with ⟨im2, him2R, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨self3, hrc, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    rw [← hf2.1] at himR
    rw [← hf2.2.1] at him1R
    rw [← hf2.2.2] at him2R
    have hrcEq := refresh_context_indexMapsEq hrc
    obtain ⟨_, hLN', hlogN', hwfN'⟩ := nested_undo_wf_rollback w64 hwfN himR
    obtain ⟨_, hLL', hlogL', hwfL'⟩ := nested_undo_wf_rollback w64 hwfL him1R
    obtain ⟨_, hLE', hlogE', hwfE'⟩ := nested_undo_wf_rollback w64 hwfE him2R
    have hnrN' := no_replacements_rollback hnrN himR
    have hnrL' := no_replacements_rollback hnrL him1R
    have hnrE' := no_replacements_rollback hnrE him2R
    refine ⟨fun _ => ?_, fun _ herr => by cases herr⟩
    refine ⟨sessionIndexNestedWF_of_eq ⟨hwfN', hnrN', hwfL', hnrL', hwfE', hnrE'⟩ hrcEq,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hrcEq.1]; exact hLN'
    · rw [← hrcEq.1]; exact hlogN'
    · rw [← hrcEq.2.1]; exact hLL'
    · rw [← hrcEq.2.1]; exact hlogL'
    · rw [← hrcEq.2.2]; exact hLE'
    · rw [← hrcEq.2.2]; exact hlogE'

end LeapRefinement.Reader.SessionIndexRollback
