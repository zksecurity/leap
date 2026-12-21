module

public import LeapRefinement.Reader.IndexInsert

/-!
# Nested Checkpoint, Commit, and Rollback Replay for `parse.IndexMap`

Establishes nested checkpoint/commit/rollback preservation of `IndexBounds.Bounded`, exact
logical length `IndexBounds.L`, and exact logical map semantics (`logicalGet`) across arbitrary
nesting of `parse.IndexMap.begin`, `materialize_identity`, `push_fresh` (given room
`L m < Usize.max` and `ClearNext m`), `insert` (including saturation at `Usize.max`), `commit`,
and `rollback`, including when a materialized prefix remains materialized across rollback.

Separates length/bounds/logical-map restoration from handle-value boundedness so raw-map
nested commits that retain replacements above the parent checkpoint cut (but below live `L`)
compose cleanly without strengthening `commit` or weakening `rollback`. Includes a raw-map
nested-commit counterexample control (`control_nested_commit_above_parent_cut_then_rollback`)
stated as a normal-return implication (not a constructed execution): assuming normal returns of
the setup calls, a replacement above the restored parent `undo.dense` violates
`p.1 < undo.dense` yet satisfies `NestedUndoWF` and rolls back cleanly on any normal return of
`rollback`.
-/

@[expose] public section

namespace LeapRefinement.Reader.IndexRollback

open Aeneas Aeneas.Std Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models
open LeapRefinement.Reader.IndexBounds

/-! ## Section 1: Exact Logical Lookup Semantics -/

/-- Logical lookup semantics of a `parse.IndexMap`: dense slot below `L m`, sparse otherwise. -/
noncomputable def logicalGet (m : parse.IndexMap) : ingest.Index → Option Std.U32
  | .Small n => if n.val < L m then slot m n.val else m.sparse.contents.lookup (.Small n)
  | .Big b => m.sparse.contents.lookup (.Big b)

private theorem usize_wrapping_sub_val (w64 : System.Platform.numBits = 64)
    (a b : Std.Usize) (h : b.val ≤ a.val) :
    (Std.Usize.wrapping_sub a b).val = a.val - b.val := by
  have ha := a.hBounds
  have hbits : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  rw [Std.Usize.wrapping_sub, UScalar.wrapping_sub_val_eq, UScalar.size, hbits]
  have ha64 : a.val < 2 ^ 64 := by rwa [hbits] at ha
  have : a.val + (2 ^ 64 - b.val) = 2 ^ 64 + (a.val - b.val) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Under `Bounded m` on 64-bit, `parse.IndexMap.get` computes `logicalGet m` on every key. -/
theorem get_eq_logicalGet (w64 : System.Platform.numBits = 64) {m : parse.IndexMap}
    (b : Bounded m) (idx : ingest.Index) :
    m.get idx = .ok (logicalGet m idx) := by
  cases idx with
  | Big k =>
    unfold parse.IndexMap.get logicalGet
    have hlookup := hashMap_get_spec _ ingest.Index.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher eqSpec_ingest_index
      m.sparse (.Big k)
    have hborrow : core.borrow.Borrow.Blanket ingest.Index =
        (⟨fun i => Result.ok i⟩ : core.borrow.Borrow ingest.Index ingest.Index) := rfl
    simp only [hborrow, Std.bind_ok, hlookup]
    rfl
  | Small n =>
    unfold logicalGet
    by_cases hltId : n.val < m.identity.val
    · have hltL : n.val < L m := Nat.lt_of_lt_of_le hltId (by unfold L; omega)
      obtain ⟨x, hget, hslot, _⟩ := get_identity w64 b hltId
      simp only [hltL, ↓reduceIte, hslot, hget]
    · obtain ⟨k, conv, eq⟩ := convert w64 n
      have hgeId : ¬ k < m.identity := by
        change ¬ k.val < m.identity.val; omega
      have hsub : (Std.Usize.wrapping_sub k m.identity).val = n.val - m.identity.val := by
        rw [usize_wrapping_sub_val w64 k m.identity (by omega), eq]
      have hderef : m.dense.deref.val = m.dense.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
      by_cases hltL : n.val < L m
      · have hidxLt : n.val - m.identity.val < m.dense.val.length := by unfold L at hltL; omega
        simp only [hltL, ↓reduceIte, slot, hltId, ↓reduceIte]
        simp only [parse.IndexMap.get, conv, Std.bind_ok, ite_eq_right hgeId, lift,
          slice_get_usize_spec, hderef, hsub, List.getElem?_eq_getElem hidxLt]
      · have hidxGe : m.dense.val.length ≤ n.val - m.identity.val := by unfold L at hltL; omega
        simp only [hltL, ↓reduceIte]
        simp only [parse.IndexMap.get, conv, Std.bind_ok, ite_eq_right hgeId, lift,
          slice_get_usize_spec, hderef, hsub, List.getElem?_eq_none hidxGe]
        have hlookup := hashMap_get_spec _ ingest.Index.Insts.CoreHashHash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher eqSpec_ingest_index
          m.sparse (.Small n)
        have hborrow : core.borrow.Borrow.Blanket ingest.Index =
            (⟨fun i => Result.ok i⟩ : core.borrow.Borrow ingest.Index ingest.Index) := rfl
        rw [hborrow, hlookup, Std.bind_ok]
        rfl

/-- Materializing the identity prefix preserves `logicalGet` identically. -/
theorem logicalGet_materialize {m m' : parse.IndexMap} (b : Bounded m)
    (h : m.materialize_identity = .ok m') :
    logicalGet m' = logicalGet m := by
  obtain ⟨_, hL, _, hsp, _⟩ := materialize b h
  funext idx
  cases idx with
  | Big k => simp [logicalGet, hsp]
  | Small n =>
    simp only [logicalGet, hL, hsp, materialize_slot h]

/-- `push_fresh` sets slot `L m` to `v` and preserves `logicalGet` on all other keys. -/
theorem logicalGet_push_fresh (w64 : System.Platform.numBits = 64)
    {m m' : parse.IndexMap} {v : Std.U32}
    (b : Bounded m) (room : L m < Usize.max) (clear : ClearNext m)
    (h : m.push_fresh v = .ok m') :
    (∀ j, j < L m → slot m' j = slot m j) ∧
    slot m' (L m) = some v ∧
    ∀ idx, logicalGet m' idx =
      match idx with
      | .Small n => if n.val = L m then some v else logicalGet m (.Small n)
      | .Big b => logicalGet m (.Big b) := by
  have hslots : (∀ j, j < L m → slot m' j = slot m j) ∧ slot m' (L m) = some v := by
    unfold parse.IndexMap.push_fresh at h
    rcases bind_eq_ok h with ⟨isEmp, hisEmp, h⟩
    simp only [alloc.vec.Vec.is_empty] at hisEmp
    cases Result.ok_injective hisEmp
    by_cases hemp : m.dense.val.isEmpty = true
    · have hnil : m.dense.val = [] := List.isEmpty_iff.mp hemp
      have hLm : L m = m.identity.val := by simp [L, hnil]
      simp only [hemp, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨ci, hci, h⟩
      simp only [lift] at hci; cases Result.ok_injective hci
      by_cases heq : UScalar.cast .Usize v = m.identity
      · simp only [heq, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨i1, hi1, h⟩
        simp only [lift] at hi1; cases Result.ok_injective hi1
        cases Result.ok_injective h
        have hinc : (Std.Usize.wrapping_add m.identity 1#usize).val = m.identity.val + 1 :=
          succ_val (by omega)
        have hvId : v.val = m.identity.val := by
          have hv := v.hBounds
          rw [UScalarTy.U32_numBits_eq] at hv
          have hcast : (UScalar.cast .Usize v).val = v.val := by
            rw [UScalar.cast_val_eq, show UScalarTy.Usize.numBits = 64 by simp [UScalarTy.numBits, w64]]
            exact Nat.mod_eq_of_lt (by omega)
          rw [← heq, hcast]
        constructor
        · intro j hj
          have hjId : j < m.identity.val := by omega
          simp only [slot, hinc, show j < m.identity.val + 1 by omega, hjId, ↓reduceIte]
        · simp only [slot, hLm, hinc, show m.identity.val < m.identity.val + 1 by omega, ↓reduceIte,
            Option.some.injEq]
          apply UScalar.eq_of_val_eq
          have hv := v.hBounds
          rw [UScalarTy.U32_numBits_eq] at hv
          simp only [identityAt, ← hvId, Nat.mod_eq_of_lt hv]
          rfl
      · simp only [heq, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨d, hd, h⟩
        cases Result.ok_injective h
        have hdVal : d.val = m.dense.val ++ [v] := vec_push_val hd
        constructor
        · intro j hj
          have hjId : j < m.identity.val := by omega
          simp only [slot, hjId, ↓reduceIte]
        · simp only [slot, hLm, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, hdVal, hnil, List.nil_append,
            List.getElem?_cons_zero]
    · have hne : m.dense.val.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_eq_ok h with ⟨d, hd, h⟩
      cases Result.ok_injective h
      have hdVal : d.val = m.dense.val ++ [v] := vec_push_val hd
      constructor
      · intro j hj
        unfold slot
        by_cases hjId : j < m.identity.val
        · simp only [hjId, ↓reduceIte]
        · simp only [hjId, ↓reduceIte, hdVal]
          exact List.getElem?_append_left (by unfold L at hj; omega)
      · unfold slot
        have hnot : ¬ (L m < m.identity.val) := by unfold L; omega
        simp only [hnot, ↓reduceIte, hdVal, show L m - m.identity.val = m.dense.val.length by
          unfold L; omega, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero]
  obtain ⟨_, hL', hsp', _⟩ := push_value w64 b room clear h
  refine ⟨hslots.1, hslots.2, fun idx => ?_⟩
  cases idx with
  | Big k => simp [logicalGet, hsp']
  | Small n =>
    simp only [logicalGet, hL', hsp']
    by_cases hlt : n.val < L m
    · have hlt' : n.val < L m + 1 := by omega
      have hne : n.val ≠ L m := by omega
      simp only [hlt', hlt, hne, ↓reduceIte, hslots.1 n.val hlt]
    · by_cases heq : n.val = L m
      · simp only [heq, show L m < L m + 1 by omega, ↓reduceIte, hslots.2]
      · have hgt : ¬ (n.val < L m + 1) := by omega
        simp only [hgt, hlt, heq, ↓reduceIte]

/-! ## Section 2: Replay Algebra -/

/-- Replaying `IndexUndo.replacements` newest-first onto a dense slot function. -/
def replayDense (rs : List (Std.Usize × Std.U32)) (f : Nat → Option Std.U32) :
    Nat → Option Std.U32 :=
  rs.foldr (fun p g => Function.update g p.1.val (some p.2)) f

/-- Replaying `IndexUndo.sparse` newest-first onto a sparse lookup function. -/
noncomputable def replaySparse (es : List (ingest.Index × Option Std.U32))
    (f : ingest.Index → Option Std.U32) : ingest.Index → Option Std.U32 :=
  letI := Classical.decEq ingest.Index
  es.foldr (fun e g => Function.update g e.1 e.2) f

/-- Logical map obtained by replaying replacement suffix `rs`, truncating dense to `savedLen`,
and replaying sparse suffix `ss`. -/
noncomputable def replayMap (m : parse.IndexMap) (savedLen : Nat)
    (rs : List (Std.Usize × Std.U32)) (ss : List (ingest.Index × Option Std.U32)) :
    ingest.Index → Option Std.U32
  | .Small n =>
    if n.val < savedLen then replayDense rs (slot m) n.val
    else replaySparse ss m.sparse.contents.lookup (.Small n)
  | .Big b => replaySparse ss m.sparse.contents.lookup (.Big b)

theorem replayDense_nil (f : Nat → Option Std.U32) : replayDense [] f = f := rfl

theorem replaySparse_nil (f : ingest.Index → Option Std.U32) : replaySparse [] f = f := rfl

theorem replayDense_append (rs1 rs2 : List (Std.Usize × Std.U32)) (f : Nat → Option Std.U32) :
    replayDense (rs1 ++ rs2) f = replayDense rs1 (replayDense rs2 f) := by
  simp [replayDense, List.foldr_append]

theorem replaySparse_append (es1 es2 : List (ingest.Index × Option Std.U32))
    (f : ingest.Index → Option Std.U32) :
    replaySparse (es1 ++ es2) f = replaySparse es1 (replaySparse es2 f) := by
  simp [replaySparse, List.foldr_append]

theorem replayDense_congr_pointwise (rs : List (Std.Usize × Std.U32))
    {f g : Nat → Option Std.U32} {j : Nat} (hfg : f j = g j) :
    replayDense rs f j = replayDense rs g j := by
  induction rs with
  | nil => exact hfg
  | cons p ps ih =>
    simp only [replayDense, List.foldr_cons] at ih ⊢
    by_cases h : j = p.1.val
    · subst h; simp
    · simp [Function.update_of_ne h, ih]

theorem replayDense_unchanged_of_forall_ne (rs : List (Std.Usize × Std.U32))
    (f : Nat → Option Std.U32) {j : Nat} (hne : ∀ p ∈ rs, p.1.val ≠ j) :
    replayDense rs f j = f j := by
  induction rs with
  | nil => rfl
  | cons p ps ih =>
    simp only [replayDense, List.foldr_cons] at ih ⊢
    have hp : j ≠ p.1.val := Ne.symm (hne p (List.mem_cons_self ..))
    rw [Function.update_of_ne hp]
    exact ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))

theorem replaySparse_congr_pointwise (es : List (ingest.Index × Option Std.U32))
    {f g : ingest.Index → Option Std.U32} {k : ingest.Index} (hfg : f k = g k) :
    replaySparse es f k = replaySparse es g k := by
  let _ := Classical.decEq ingest.Index
  induction es with
  | nil => exact hfg
  | cons e es ih =>
    simp only [replaySparse, List.foldr_cons] at ih ⊢
    by_cases h : k = e.1
    · subst h; simp
    · simp [Function.update_of_ne h, ih]

theorem replaySparse_unchanged_of_forall_ne (es : List (ingest.Index × Option Std.U32))
    (f : ingest.Index → Option Std.U32) {k : ingest.Index} (hne : ∀ e ∈ es, e.1 ≠ k) :
    replaySparse es f k = f k := by
  let _ := Classical.decEq ingest.Index
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [replaySparse, List.foldr_cons] at ih ⊢
    have he : k ≠ e.1 := Ne.symm (hne e (List.mem_cons_self ..))
    rw [Function.update_of_ne he]
    exact ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))

theorem replaySparse_lower_bound (es : List (ingest.Index × Option Std.U32))
    {f : ingest.Index → Option Std.U32} {bound : Nat}
    (hf : ∀ (k : Std.U64) (x : Std.U32), f (.Small k) = some x → bound ≤ k.val)
    (hes : ∀ e ∈ es, ∀ k : Std.U64, e.1 = .Small k → bound ≤ k.val) :
    ∀ (k : Std.U64) (x : Std.U32), replaySparse es f (.Small k) = some x → bound ≤ k.val := by
  let _ := Classical.decEq ingest.Index
  induction es with
  | nil => exact hf
  | cons e es ih =>
    intro k x hx
    simp only [replaySparse, List.foldr_cons] at hx
    by_cases hk : ingest.Index.Small k = e.1
    · exact hes e (List.mem_cons_self ..) k hk.symm
    · rw [Function.update_of_ne hk] at hx
      exact ih (fun q hq => hes q (List.mem_cons_of_mem _ hq)) k x hx

private theorem vec_pop_getLast {T : Type} {v v' : alloc.vec.Vec T} {o : Option T}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = .ok (o, v')) :
    o = v.val.getLast? ∧ v'.val = v.val.dropLast := by
  simp only [alloc.vec.Vec.pop] at h
  cases hl : v.val.getLast? with
  | none =>
    simp only [hl] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, by simp [alloc.vec.Vec.from_val, List.dropLast_eq_take]⟩
  | some x =>
    simp only [hl] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, by simp [alloc.vec.Vec.from_val, List.dropLast_eq_take]⟩

private theorem vec_index_ok {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = .ok x) :
    v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
    Slice.getElem?_Usize_eq] at h
  cases hg : v.slice.val[i.val]? with
  | none => simp [hg] at h
  | some y =>
    simp only [hg] at h
    cases Result.ok_injective h
    exact hg

private theorem vec_len_val {T : Type} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.len v).val = v.val.length := by
  simp [alloc.vec.Vec.len, Usize.ofNatCore, UScalar.ofNatCore_val_eq]

private theorem replayMap_with_undo (m : parse.IndexMap) (u : Option parse.IndexUndo)
    (savedLen : Nat) (rs : List (Std.Usize × Std.U32)) (ss : List (ingest.Index × Option Std.U32)) :
    replayMap { m with undo := u } savedLen rs ss = replayMap m savedLen rs ss := by
  funext idx; cases idx <;> rfl

theorem replayMap_nil (m : parse.IndexMap) :
    replayMap m (L m) [] [] = logicalGet m := by
  funext idx
  cases idx <;> simp [replayMap, logicalGet, replayDense, replaySparse]

/-! ## Section 3: Nested Checkpoint Stack Invariant (`NestedUndoWF`) -/

/-- Extract `(savedLen, replCut, sparseCut)` frames for every open checkpoint in `u`,
ordered outermost-first to innermost-last. -/
def undoFramesAux : List (Std.Usize × Std.Usize × Std.Usize) → Nat → Nat → Nat →
    List (Nat × Nat × Nat)
  | [], rCut, sCut, curDense => [(curDense, rCut, sCut)]
  | (d, r, s) :: rest, rCut, sCut, curDense =>
    (d.val, rCut, sCut) :: undoFramesAux rest r.val s.val curDense

/-- Open checkpoint frames of `u`, outermost-first. -/
def undoFrames (u : parse.IndexUndo) : List (Nat × Nat × Nat) :=
  undoFramesAux u.checkpoints.val 0 0 u.dense.val

theorem undoFramesAux_length (l : List (Std.Usize × Std.Usize × Std.Usize)) (r s d : Nat) :
    (undoFramesAux l r s d).length = l.length + 1 := by
  induction l generalizing r s with
  | nil => rfl
  | cons p ps ih => simp [undoFramesAux, ih]

theorem undoFramesAux_append_singleton (l : List (Std.Usize × Std.Usize × Std.Usize))
    (r0 s0 : Nat) (d r s : Std.Usize) (cur : Nat) :
    undoFramesAux (l ++ [(d, r, s)]) r0 s0 cur =
      undoFramesAux l r0 s0 d.val ++ [(cur, r.val, s.val)] := by
  induction l generalizing r0 s0 with
  | nil => simp [undoFramesAux]
  | cons p ps ih =>
    rcases p with ⟨dp, rp, sp⟩
    simp [undoFramesAux, ih]

/-- Adjacent-pair predicate along a list of `(savedLen, replCut, sparseCut)` boundaries. -/
def AdjacentChain (P : (Nat × Nat × Nat) → (Nat × Nat × Nat) → Prop) :
    List (Nat × Nat × Nat) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => P a b ∧ AdjacentChain P (b :: rest)

private theorem list_exists_append_last {α : Type _} {l : List α} (h : l ≠ []) :
    ∃ init a, l = init ++ [a] :=
  ⟨l.dropLast, l.getLast h, (List.dropLast_append_getLast h).symm⟩

private theorem undoFrames_ne_nil (u : parse.IndexUndo) : undoFrames u ≠ [] := by
  intro hnil
  have h := undoFramesAux_length u.checkpoints.val 0 0 u.dense.val
  rw [undoFrames] at hnil
  rw [hnil] at h
  simp at h

theorem adjacentChain_append_singleton {P : (Nat × Nat × Nat) → (Nat × Nat × Nat) → Prop}
    {xs : List (Nat × Nat × Nat)} {a b : Nat × Nat × Nat} :
    AdjacentChain P (xs ++ [a, b]) ↔ AdjacentChain P (xs ++ [a]) ∧ P a b := by
  induction xs with
  | nil => simp [AdjacentChain]
  | cons x xs ih =>
    cases xs with
    | nil => simp [AdjacentChain]
    | cons y ys =>
      simp only [List.cons_append, AdjacentChain] at ih ⊢
      rw [ih, and_assoc]

theorem adjacentChain_replace_last {P : (Nat × Nat × Nat) → (Nat × Nat × Nat) → Prop}
    {xs : List (Nat × Nat × Nat)} {a b b' : Nat × Nat × Nat}
    (h : AdjacentChain P (xs ++ [a, b])) (hab' : P a b') :
    AdjacentChain P (xs ++ [a, b']) := by
  rw [adjacentChain_append_singleton] at h ⊢
  exact ⟨h.1, hab'⟩

theorem adjacentChain_merge_last {P : (Nat × Nat × Nat) → (Nat × Nat × Nat) → Prop}
    {xs : List (Nat × Nat × Nat)} {a b c : Nat × Nat × Nat}
    (h : AdjacentChain P (xs ++ [a, b, c])) (hac : P a c) :
    AdjacentChain P (xs ++ [a, c]) := by
  have h1 : xs ++ [a, b, c] = (xs ++ [a]) ++ [b, c] := by simp [List.append_assoc]
  rw [h1, adjacentChain_append_singleton] at h
  have h2 : (xs ++ [a]) ++ [b] = xs ++ [a, b] := by simp [List.append_assoc]
  rw [h2, adjacentChain_append_singleton] at h
  rw [adjacentChain_append_singleton]
  exact ⟨h.1.1, hac⟩

theorem adjacentChain_drop_last {P : (Nat × Nat × Nat) → (Nat × Nat × Nat) → Prop}
    {xs : List (Nat × Nat × Nat)} {a b : Nat × Nat × Nat}
    (h : AdjacentChain P (xs ++ [a, b])) :
    AdjacentChain P (xs ++ [a]) :=
  (adjacentChain_append_singleton.mp h).1

/-- Per-segment structural condition between adjacent checkpoint boundaries `(d_a, r_a, s_a)` and
`(d_b, r_b, s_b)` in `undoFrames u ++ [(L m, u.replacements.length, u.sparse.length)]`.

Notice that replacement indices in segment `take r_b` are bounded by `d_b` (not `d_a`): for the
topmost segment `r_b = u.replacements.length` and `d_b = L m`, permitting replacements above the
active `undo.dense` after an inner `commit` while guaranteeing every entry in `take r_t` stays
strictly below the length `d_{t+1}` restored when frame `t + 1` rolls back. -/
def SegmentOK (u : parse.IndexUndo) (a b : Nat × Nat × Nat) : Prop :=
  a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2 ∧
  (∀ p ∈ u.replacements.val.take b.2.1, p.1.val < b.1) ∧
  (∀ e ∈ u.sparse.val.drop a.2.2, ∀ k : Std.U64, e.1 = .Small k → a.1 ≤ k.val)

/-- Full nested checkpoint/undo invariant for a live `parse.IndexMap` against an abstract stack
`snaps` of `(savedLen, savedLogicalMap)` snapshots (outermost-first). -/
def NestedUndoWF (m : parse.IndexMap)
    (snaps : List (Nat × (ingest.Index → Option Std.U32))) : Prop :=
  Bounded m ∧
  match m.undo with
  | none => snaps = []
  | some u =>
    let fs := undoFrames u
    let tail := (L m, u.replacements.val.length, u.sparse.val.length)
    (∀ p ∈ u.replacements.val, m.identity.val ≤ p.1.val) ∧
    AdjacentChain (SegmentOK u) (fs ++ [tail]) ∧
    snaps.length = fs.length ∧
    ∀ (t : Nat) (hf : t < fs.length) (hs : t < snaps.length),
      let fr := fs[t]
      snaps[t].1 = fr.1 ∧
      replayMap m fr.1 (u.replacements.val.drop fr.2.1) (u.sparse.val.drop fr.2.2) = snaps[t].2

/-! ### Helper Lemmas on `SegmentOK` and `AdjacentChain` -/

private theorem adjacentChain_mono_to_last {u : parse.IndexUndo}
    {xs : List (Nat × Nat × Nat)} {last : Nat × Nat × Nat}
    (hc : AdjacentChain (SegmentOK u) (xs ++ [last])) :
    ∀ fr ∈ xs, fr.1 ≤ last.1 ∧ fr.2.1 ≤ last.2.1 ∧ fr.2.2 ≤ last.2.2 := by
  induction xs with
  | nil => intro fr h; simp at h
  | cons x xs ih =>
    intro fr hfr
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at hfr
      subst hfr
      simp only [List.singleton_append, AdjacentChain] at hc
      exact ⟨hc.1.1, hc.1.2.1, hc.1.2.2.1⟩
    | cons y ys =>
      simp only [List.cons_append, AdjacentChain] at hc
      rcases List.mem_cons.mp hfr with rfl | hmem
      · have hy := ih hc.2 y (List.mem_cons_self ..)
        exact ⟨Nat.le_trans hc.1.1 hy.1, Nat.le_trans hc.1.2.1 hy.2.1,
          Nat.le_trans hc.1.2.2.1 hy.2.2⟩
      · exact ih hc.2 fr hmem

private theorem adjacentChain_mem_sparse_lower {u : parse.IndexUndo}
    {xs : List (Nat × Nat × Nat)} {last : Nat × Nat × Nat}
    (hc : AdjacentChain (SegmentOK u) (xs ++ [last])) :
    ∀ fr ∈ xs, ∀ e ∈ u.sparse.val.drop fr.2.2, ∀ k : Std.U64, e.1 = .Small k → fr.1 ≤ k.val := by
  induction xs with
  | nil => intro fr h; simp at h
  | cons x xs ih =>
    intro fr hfr
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at hfr
      subst hfr
      simp only [List.singleton_append, AdjacentChain] at hc
      exact hc.1.2.2.2.2
    | cons y ys =>
      simp only [List.cons_append, AdjacentChain] at hc
      rcases List.mem_cons.mp hfr with rfl | hmem
      · exact hc.1.2.2.2.2
      · exact ih hc.2 fr hmem

private theorem adjacentChain_repl_lt_last {u : parse.IndexUndo}
    {xs : List (Nat × Nat × Nat)} {last : Nat × Nat × Nat}
    (hne : xs ≠ [])
    (hc : AdjacentChain (SegmentOK u) (xs ++ [last])) :
    ∀ p ∈ u.replacements.val.take last.2.1, p.1.val < last.1 := by
  obtain ⟨init, a, rfl⟩ := list_exists_append_last hne
  have h1 : (init ++ [a]) ++ [last] = init ++ [a, last] := by simp [List.append_assoc]
  rw [h1, adjacentChain_append_singleton] at hc
  exact hc.2.2.2.2.1

private theorem adjacentChain_map_segment {P Q : (Nat × Nat × Nat) → (Nat × Nat × Nat) → Prop}
    {xs : List (Nat × Nat × Nat)}
    (himp : ∀ a b, P a b → Q a b) (h : AdjacentChain P xs) :
    AdjacentChain Q xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      exact ⟨himp x y h.1, ih h.2⟩

/-! ## Section 4: Empty, Default, Seed, Begin, Materialize, Push, and Insert -/

theorem nested_undo_wf_empty {m : parse.IndexMap}
    (id : m.identity = 0#usize) (d : m.dense.val = [])
    (sp : m.sparse.contents.entries = []) (hu : m.undo = none) :
    NestedUndoWF m [] ∧ L m = 0 := by
  obtain ⟨bm, hL⟩ := empty id d sp
  exact ⟨⟨bm, by simp [hu]⟩, hL⟩

theorem nested_undo_wf_default {m : parse.IndexMap}
    (h : parse.IndexMap.Insts.CoreDefaultDefault.default = .ok m) :
    NestedUndoWF m [] ∧ L m = 0 := by
  obtain ⟨bm, hL⟩ := default_map h
  have hu : m.undo = none := by
    unfold parse.IndexMap.Insts.CoreDefaultDefault.default at h
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default, Std.bind_ok] at h
    cases Result.ok_injective h
    rfl
  exact ⟨⟨bm, by simp [hu]⟩, hL⟩

/-- `parse.IndexMap.begin` pushes the current `(L m, logicalGet m)` snapshot onto `snaps`
at arbitrary nesting depth. -/
theorem nested_undo_wf_begin {m m' : parse.IndexMap}
    {snaps : List (Nat × (ingest.Index → Option Std.U32))}
    (hwf : NestedUndoWF m snaps)
    (h : m.begin = .ok m') :
    NestedUndoWF m' (snaps ++ [(L m, logicalGet m)]) := by
  rcases hwf with ⟨bm, hmatch⟩
  unfold parse.IndexMap.begin at h
  rcases bind_eq_ok h with ⟨len, hlen, h⟩
  have hlenVal : len.val = L m := len_value bm hlen
  cases hu : m.undo with
  | none =>
    simp only [hu] at hmatch h
    subst hmatch
    rcases bind_eq_ok h with ⟨iu, hiu, h⟩
    cases Result.ok_injective h
    unfold parse.IndexUndo.Insts.CoreDefaultDefault.default at hiu
    rcases bind_eq_ok hiu with ⟨vr, hvr, hiu⟩
    rcases bind_eq_ok hiu with ⟨vs, hvs, hiu⟩
    rcases bind_eq_ok hiu with ⟨vc, hvc, hiu⟩
    cases Result.ok_injective hiu
    have hvr0 : vr.val = [] := by
      unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hvr
      cases Result.ok_injective hvr; rfl
    have hvs0 : vs.val = [] := by
      unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hvs
      cases Result.ok_injective hvs; rfl
    have hvc0 : vc.val = [] := by
      unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hvc
      cases Result.ok_injective hvc; rfl
    refine ⟨bm, ?_⟩
    dsimp only
    have hfs : undoFrames { dense := len, replacements := vr, sparse := vs, checkpoints := vc } =
        [(L m, 0, 0)] := by
      simp [undoFrames, undoFramesAux, hvc0, hlenVal]
    have hLmEq : L { m with undo := some { dense := len, replacements := vr, sparse := vs, checkpoints := vc } } = L m := rfl
    refine ⟨by simp [hvr0], ?_, by simp [hfs], ?_⟩
    · rw [hfs, hLmEq]
      simp only [hvr0, hvs0, List.length_nil, List.singleton_append, AdjacentChain,
        SegmentOK, List.take_zero, List.drop_nil, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_self, Nat.le_refl]
    · intro t hf hs
      simp only [hfs, List.length_singleton, List.nil_append] at hf hs ⊢
      have ht : t = 0 := by omega
      subst ht
      refine ⟨rfl, ?_⟩
      simp only [hvr0, hvs0, List.drop_nil, replayMap_with_undo, List.getElem_singleton]
      exact replayMap_nil m
  | some u =>
    simp only [hu] at hmatch h
    rcases hmatch with ⟨hgeId, hchain, hlenSnaps, hsnaps⟩
    rcases bind_eq_ok h with ⟨v, hv, h⟩
    cases Result.ok_injective h
    have hvVal : v.val = u.checkpoints.val ++
        [(u.dense, alloc.vec.Vec.len u.replacements, alloc.vec.Vec.len u.sparse)] :=
      vec_push_val hv
    let u' : parse.IndexUndo := { u with dense := len, checkpoints := v }
    have hfs' : undoFrames u' =
        undoFrames u ++ [(L m, u.replacements.val.length, u.sparse.val.length)] := by
      simp only [undoFrames, u', hvVal, hlenVal, undoFramesAux_append_singleton, vec_len_val]
    have hsegEq : ∀ a b, SegmentOK u a b → SegmentOK u' a b := fun _ _ h => h
    have hLmEq : L { m with undo := some u' } = L m := rfl
    refine ⟨bm, ?_⟩
    dsimp only
    refine ⟨hgeId, ?_, by
      change (snaps ++ [(L m, logicalGet m)]).length = (undoFrames u').length
      simp [hfs', hlenSnaps], ?_⟩
    · rw [hfs', hLmEq]
      have htail : (L m, u'.replacements.val.length, u'.sparse.val.length) =
          (L m, u.replacements.val.length, u.sparse.val.length) := rfl
      rw [htail]
      have hne : undoFrames u ≠ [] := undoFrames_ne_nil u
      obtain ⟨init, lastF, hlastF⟩ := list_exists_append_last hne
      rw [hlastF] at hchain ⊢
      have heq1 : (init ++ [lastF]) ++
          [(L m, u.replacements.val.length, u.sparse.val.length)] ++
          [(L m, u.replacements.val.length, u.sparse.val.length)] =
          (init ++ [lastF]) ++
          [(L m, u.replacements.val.length, u.sparse.val.length),
           (L m, u.replacements.val.length, u.sparse.val.length)] := by
        simp [List.append_assoc]
      rw [heq1, adjacentChain_append_singleton]
      refine ⟨adjacentChain_map_segment hsegEq hchain, ?_⟩
      refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_, ?_⟩
      · have hrepl := adjacentChain_repl_lt_last hne (by rw [hlastF]; exact hchain)
        exact hrepl
      · intro e he; simp at he
    · intro t hf hs
      have hf' : t < (undoFrames u ++ [(L m, u.replacements.val.length, u.sparse.val.length)]).length := by
        rwa [← hfs']
      simp only [List.length_append, List.length_singleton] at hf' hs
      by_cases ht : t < (undoFrames u).length
      · have hts : t < snaps.length := by omega
        have h1 := hsnaps t ht hts
        have hgetF : (undoFrames u')[t]'hf = (undoFrames u)[t]'ht := by
          simp [hfs', List.getElem_append_left ht]
        have hgetS : (snaps ++ [(L m, logicalGet m)])[t] = snaps[t]'hts :=
          List.getElem_append_left hts
        rw [hgetF, hgetS]
        simpa [replayMap_with_undo] using h1
      · have htEq : t = (undoFrames u).length := by omega
        have htEqS : t = snaps.length := by omega
        have hgetF : (undoFrames u')[t]'hf = (L m, u.replacements.val.length, u.sparse.val.length) := by
          simp [hfs', htEq]
        have hgetS : (snaps ++ [(L m, logicalGet m)])[t] = (L m, logicalGet m) := by
          simp [htEqS]
        rw [hgetF, hgetS]
        refine ⟨rfl, ?_⟩
        simp only [List.drop_length, replayMap_with_undo, replayMap_nil]

/-- `materialize_identity` preserves `NestedUndoWF m snaps` with unchanged snapshots. -/
theorem nested_undo_wf_materialize {m m' : parse.IndexMap}
    {snaps : List (Nat × (ingest.Index → Option Std.U32))}
    (hwf : NestedUndoWF m snaps)
    (h : m.materialize_identity = .ok m') :
    NestedUndoWF m' snaps := by
  rcases hwf with ⟨bm, hmatch⟩
  obtain ⟨bm', hL', hid', hsp', hu'⟩ := materialize bm h
  refine ⟨bm', ?_⟩
  rw [hu']
  cases hu : m.undo with
  | none => simpa [hu] using hmatch
  | some u =>
    simp only [hu] at hmatch
    rcases hmatch with ⟨hgeId, hchain, hlenS, hsnaps⟩
    refine ⟨fun p _ => by rw [hid']; exact Nat.zero_le _, by rwa [hL'], hlenS, ?_⟩
    intro t hf hs
    obtain ⟨h1, h2⟩ := hsnaps t hf hs
    refine ⟨h1, ?_⟩
    rw [← h2]
    funext idx
    cases idx with
    | Big k => simp [replayMap, hsp']
    | Small n =>
      simp only [replayMap, hsp']
      split
      · exact replayDense_congr_pointwise _ (materialize_slot h n.val)
      · rfl

/-- `push_fresh` preserves `NestedUndoWF m snaps` with unchanged snapshots and increases `L` by 1. -/
theorem nested_undo_wf_push_fresh (w64 : System.Platform.numBits = 64)
    {m m' : parse.IndexMap} {v : Std.U32}
    {snaps : List (Nat × (ingest.Index → Option Std.U32))}
    (hwf : NestedUndoWF m snaps) (room : L m < Usize.max) (clear : ClearNext m)
    (h : m.push_fresh v = .ok m') :
    NestedUndoWF m' snaps ∧ L m' = L m + 1 := by
  rcases hwf with ⟨bm, hmatch⟩
  obtain ⟨bm', hL', hsp', hu'⟩ := push_value w64 bm room clear h
  obtain ⟨hslots, _, _⟩ := logicalGet_push_fresh w64 bm room clear h
  refine ⟨⟨bm', ?_⟩, hL'⟩
  rw [hu']
  cases hu : m.undo with
  | none => simpa [hu] using hmatch
  | some u =>
    simp only [hu] at hmatch
    rcases hmatch with ⟨hgeId, hchain, hlenS, hsnaps⟩
    have hne : undoFrames u ≠ [] := undoFrames_ne_nil u
    have hreplLt : ∀ p ∈ u.replacements.val, p.1.val < L m := by
      have hr := adjacentChain_repl_lt_last hne hchain
      simpa [List.take_length] using hr
    have hgeId' : ∀ p ∈ u.replacements.val, m'.identity.val ≤ p.1.val := by
      intro p hp
      have hpGe := hgeId p hp
      have hpLt := hreplLt p hp
      have hdNe : m.dense.val ≠ [] := by
        intro hnil
        unfold L at hpLt; rw [hnil, List.length_nil, Nat.add_zero] at hpLt; omega
      have hneB : m.dense.val.isEmpty = false := by
        cases hd : m.dense.val with
        | nil => exact absurd hd hdNe
        | cons _ _ => rfl
      have hidEq : m'.identity = m.identity := by
        unfold parse.IndexMap.push_fresh at h
        rcases bind_eq_ok h with ⟨b0, hb0, h⟩
        simp only [alloc.vec.Vec.is_empty, hneB] at hb0
        cases Result.ok_injective hb0
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases bind_eq_ok h with ⟨_, _, h⟩
        cases Result.ok_injective h
        rfl
      rw [hidEq]; exact hpGe
    obtain ⟨init, lastF, hlastF⟩ := list_exists_append_last hne
    have hchain' : AdjacentChain (SegmentOK u)
        (undoFrames u ++ [(L m', u.replacements.val.length, u.sparse.val.length)]) := by
      rw [hlastF] at hchain ⊢
      have heq1 : (init ++ [lastF]) ++ [(L m, u.replacements.val.length, u.sparse.val.length)] =
          init ++ [lastF, (L m, u.replacements.val.length, u.sparse.val.length)] := by
        simp [List.append_assoc]
      have heq2 : (init ++ [lastF]) ++ [(L m', u.replacements.val.length, u.sparse.val.length)] =
          init ++ [lastF, (L m', u.replacements.val.length, u.sparse.val.length)] := by
        simp [List.append_assoc]
      rw [heq1] at hchain
      rw [heq2]
      have hlastSeg := (adjacentChain_append_singleton.mp hchain).2
      have hlastLe : lastF.1 ≤ L m := hlastSeg.1
      refine adjacentChain_replace_last hchain ⟨by omega, hlastSeg.2.1, hlastSeg.2.2.1, ?_, hlastSeg.2.2.2.2⟩
      intro p hp
      have hlt := hlastSeg.2.2.2.1 p hp
      omega
    refine ⟨hgeId', hchain', hlenS, ?_⟩
    intro t hf hs
    obtain ⟨h1, h2⟩ := hsnaps t hf hs
    have hfrLe : (undoFrames u)[t].1 ≤ L m :=
      (adjacentChain_mono_to_last hchain _ (List.getElem_mem hf)).1
    refine ⟨h1, ?_⟩
    rw [← h2]
    funext idx
    cases idx with
    | Big k => simp [replayMap, hsp']
    | Small n =>
      simp only [replayMap, hsp']
      split
      · rename_i hlt
        exact replayDense_congr_pointwise _ (hslots n.val (Nat.lt_of_lt_of_le hlt hfrLe))
      · rfl

/-- Helper: appending a replacement `(n1, old)` to `u.replacements` when `m.identity ≤ n1 < L m`
and updating `slot` at `n1` preserves `NestedUndoWF`. -/
private theorem nested_undo_wf_replace_step {m m' : parse.IndexMap}
    {snaps : List (Nat × (ingest.Index → Option Std.U32))}
    {u : parse.IndexUndo} {n1 : Std.Usize} {v : Std.U32}
    (_bm : Bounded m) (bm' : Bounded m')
    (hL' : L m' = L m) (hid' : m'.identity = m.identity) (hsp' : m'.sparse = m.sparse)
    (_hu : m.undo = some u)
    (hgeId : ∀ p ∈ u.replacements.val, m.identity.val ≤ p.1.val)
    (hchain : AdjacentChain (SegmentOK u)
      (undoFrames u ++ [(L m, u.replacements.val.length, u.sparse.val.length)]))
    (hlenS : snaps.length = (undoFrames u).length)
    (hsnaps : ∀ (t : Nat) (hf : t < (undoFrames u).length) (hs : t < snaps.length),
      let fr := (undoFrames u)[t]
      snaps[t].1 = fr.1 ∧
      replayMap m fr.1 (u.replacements.val.drop fr.2.1) (u.sparse.val.drop fr.2.2) = snaps[t].2)
    (hn1Ge : m.identity.val ≤ n1.val) (hn1Lt : n1.val < L m)
    (hslotSet : ∀ j, slot m' j = if j = n1.val then some v else slot m j)
    (hu' : (m'.undo = some u ∧ u.dense.val ≤ n1.val) ∨
      (∃ u' old, m'.undo = some u' ∧ slot m n1.val = some old ∧
        u'.dense = u.dense ∧ u'.checkpoints = u.checkpoints ∧ u'.sparse = u.sparse ∧
        u'.replacements.val = u.replacements.val ++ [(n1, old)])) :
    NestedUndoWF m' snaps := by
  have hne : undoFrames u ≠ [] := undoFrames_ne_nil u
  rcases hu' with ⟨hm'u, hgeDense⟩ | ⟨u', old, hm'u, hold, hud, hucp, husp, hurepl⟩
  · -- Unlogged replacement (`u.dense ≤ n1`): every checkpoint has `fr.1 ≤ u.dense ≤ n1`.
    refine ⟨bm', ?_⟩
    rw [hm'u]
    refine ⟨by rwa [hid'], by rwa [hL'], hlenS, ?_⟩
    intro t hf hs
    obtain ⟨h1, h2⟩ := hsnaps t hf hs
    have hfrLeDense : (undoFrames u)[t].1 ≤ u.dense.val := by
      have hlast : (undoFrames u).getLast hne =
          (u.dense.val,
            ((u.checkpoints.val.getLast?).map (fun c => c.2.1.val)).getD 0,
            ((u.checkpoints.val.getLast?).map (fun c => c.2.2.val)).getD 0) := by
        clear hsnaps hchain
        cases hcp : u.checkpoints.val using List.reverseRecOn with
        | nil => simp [undoFrames, undoFramesAux, hcp]
        | append_singleton l p =>
          rcases p with ⟨d, r, s⟩
          simp [undoFrames, hcp, undoFramesAux_append_singleton]
      have hmono : ∀ (l : List (Nat × Nat × Nat)) (last : Nat × Nat × Nat),
          AdjacentChain (SegmentOK u) (l ++ [last]) →
          ∀ fr ∈ l, fr.1 ≤ last.1 :=
        fun l last hc fr hfr => (adjacentChain_mono_to_last hc fr hfr).1
      obtain ⟨init, lastF, hlastF⟩ := list_exists_append_last hne
      have hlastVal : lastF.1 = u.dense.val := by
        have h2 : lastF = (undoFrames u).getLast hne := by simp [hlastF]
        rw [hlast] at h2
        exact congrArg Prod.fst h2
      have hmem : (undoFrames u)[t] ∈ init ++ [lastF] := by rw [← hlastF]; exact List.getElem_mem hf
      rcases List.mem_append.mp hmem with hin | hlastMem
      · have hc' : AdjacentChain (SegmentOK u) (init ++ [lastF]) := by
          rw [hlastF] at hchain
          have heq : (init ++ [lastF]) ++ [(L m, u.replacements.val.length, u.sparse.val.length)] =
              init ++ [lastF, (L m, u.replacements.val.length, u.sparse.val.length)] := by
            simp [List.append_assoc]
          rw [heq] at hchain
          exact adjacentChain_drop_last hchain
        rw [← hlastVal]
        exact hmono init lastF hc' _ hin
      · simp only [List.mem_singleton] at hlastMem
        rw [hlastMem, hlastVal]
    refine ⟨h1, ?_⟩
    rw [← h2]
    funext idx
    cases idx with
    | Big k => simp [replayMap, hsp']
    | Small n =>
      simp only [replayMap, hsp']
      split
      · rename_i hlt
        have hneN : n.val ≠ n1.val := by omega
        exact replayDense_congr_pointwise _ (by rw [hslotSet n.val, ite_eq_right hneN])
      · rfl
  · -- Logged replacement (`u'.replacements = u.replacements ++ [(n1, old)]`).
    have hfsEq : undoFrames u' = undoFrames u := by simp [undoFrames, hud, hucp]
    have hreplLen' : u'.replacements.val.length = u.replacements.val.length + 1 := by
      simp [hurepl]
    have hgeId' : ∀ p ∈ u'.replacements.val, m'.identity.val ≤ p.1.val := by
      intro p hp
      rw [hid']
      rw [hurepl, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hgeId p hp
      · exact hn1Ge
    have hchain' : AdjacentChain (SegmentOK u')
        (undoFrames u' ++ [(L m', u'.replacements.val.length, u'.sparse.val.length)]) := by
      rw [hfsEq, hL', hreplLen', husp]
      obtain ⟨init, lastF, hlastF⟩ := list_exists_append_last hne
      rw [hlastF] at hchain ⊢
      have heq1 : (init ++ [lastF]) ++ [(L m, u.replacements.val.length, u.sparse.val.length)] =
          init ++ [lastF, (L m, u.replacements.val.length, u.sparse.val.length)] := by
        simp [List.append_assoc]
      have heq2 : (init ++ [lastF]) ++ [(L m, u.replacements.val.length + 1, u.sparse.val.length)] =
          init ++ [lastF, (L m, u.replacements.val.length + 1, u.sparse.val.length)] := by
        simp [List.append_assoc]
      rw [heq1, adjacentChain_append_singleton] at hchain
      rw [heq2, adjacentChain_append_singleton]
      have hprefixBound : ∀ fr ∈ init ++ [lastF], fr.2.1 ≤ u.replacements.val.length := by
        intro fr hfr
        have hc0 : AdjacentChain (SegmentOK u)
            ((init ++ [lastF]) ++ [(L m, u.replacements.val.length, u.sparse.val.length)]) := by
          rw [heq1, adjacentChain_append_singleton]; exact hchain
        exact (adjacentChain_mono_to_last hc0 fr hfr).2.1
      have hliftPrefix : ∀ (xs : List (Nat × Nat × Nat)),
          (∀ fr ∈ xs, fr.2.1 ≤ u.replacements.val.length) →
          AdjacentChain (SegmentOK u) xs →
          AdjacentChain (SegmentOK u') xs := by
        intro xs hbd hc
        induction xs with
        | nil => trivial
        | cons x xs ih =>
          cases xs with
          | nil => trivial
          | cons y ys =>
            have hy : y.2.1 ≤ u.replacements.val.length := hbd y (by simp)
            refine ⟨⟨hc.1.1, hc.1.2.1, hc.1.2.2.1, ?_, ?_⟩,
              ih (fun fr hfr => hbd fr (List.mem_cons_of_mem _ hfr)) hc.2⟩
            · intro p hp
              rw [hurepl, List.take_append_of_le_length hy] at hp
              exact hc.1.2.2.2.1 p hp
            · rw [husp]; exact hc.1.2.2.2.2
      refine ⟨hliftPrefix _ hprefixBound hchain.1, ?_⟩
      rcases hchain.2 with ⟨hdLe, hrLe, hsLe, hreplB, hspB⟩
      refine ⟨hdLe, by dsimp only at hrLe ⊢; omega, hsLe, ?_, ?_⟩
      · intro p hp
        rw [← hreplLen', List.take_length, hurepl, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hreplB p (by simpa [List.take_length] using hp)
        · exact hn1Lt
      · rw [husp]; exact hspB
    refine ⟨bm', ?_⟩
    rw [hm'u]
    refine ⟨hgeId', hchain', by rw [hfsEq]; exact hlenS, ?_⟩
    intro t hf hs
    rw [hfsEq] at hf
    obtain ⟨h1, h2⟩ := hsnaps t hf hs
    have hfrLe : (undoFrames u)[t].2.1 ≤ u.replacements.val.length :=
      (adjacentChain_mono_to_last hchain _ (List.getElem_mem hf)).2.1
    simp only [hfsEq]
    refine ⟨h1, ?_⟩
    rw [← h2]
    funext idx
    cases idx with
    | Big k => simp [replayMap, hsp', husp]
    | Small n =>
      simp only [replayMap, hsp', husp]
      split
      · rw [hurepl, List.drop_append_of_le_length hfrLe, replayDense_append]
        apply replayDense_congr_pointwise
        simp only [replayDense, List.foldr_cons, List.foldr_nil]
        by_cases hne : n.val = n1.val
        · rw [hne]; simp [hold]
        · rw [Function.update_of_ne hne, hslotSet n.val, ite_eq_right hne]
      · rfl

/-- Helper: updating `m.sparse` at key `i` (with `Small k → L m ≤ k.val`) and appending
`(i, old)` to `u.sparse` preserves `NestedUndoWF`. -/
private theorem nested_undo_wf_sparse_step {m m' : parse.IndexMap}
    {snaps : List (Nat × (ingest.Index → Option Std.U32))}
    {i : ingest.Index} {old : Option Std.U32}
    (hwf : NestedUndoWF m snaps) (bm' : Bounded m')
    (hid' : m'.identity = m.identity) (hd' : m'.dense = m.dense)
    (hlower : ∀ k : Std.U64, i = .Small k → L m ≤ k.val)
    (hold : m.sparse.contents.lookup i = old)
    (hother : ∀ q, q ≠ i → m'.sparse.contents.lookup q = m.sparse.contents.lookup q)
    (hundo : match m.undo with
      | none => m'.undo = none
      | some u => ∃ u', m'.undo = some u' ∧
          u'.dense = u.dense ∧ u'.checkpoints = u.checkpoints ∧ u'.replacements = u.replacements ∧
          (u'.sparse.val = u.sparse.val ++ [(i, old)] ∨
            (u'.sparse = u.sparse ∧ m'.sparse.contents.lookup i = old))) :
    NestedUndoWF m' snaps := by
  rcases hwf with ⟨bm, hmatch⟩
  have hL' : L m' = L m := by simp [L, hid', hd']
  have hslot' : slot m' = slot m := by funext j; simp [slot, hid', hd']
  refine ⟨bm', ?_⟩
  cases hu : m.undo with
  | none =>
    simp only [hu] at hmatch hundo
    rw [hundo]; exact hmatch
  | some u =>
    simp only [hu] at hmatch hundo
    rcases hmatch with ⟨hgeId, hchain, hlenS, hsnaps⟩
    rcases hundo with ⟨u', hm'u, hud, hucp, hurepl, hspCase⟩
    have hfsEq : undoFrames u' = undoFrames u := by simp [undoFrames, hud, hucp]
    have hne : undoFrames u ≠ [] := undoFrames_ne_nil u
    rw [hm'u]
    rcases hspCase with hspApp | ⟨hspEq, hsame⟩
    · have hspLen' : u'.sparse.val.length = u.sparse.val.length + 1 := by simp [hspApp]
      have hchain' : AdjacentChain (SegmentOK u')
          (undoFrames u' ++ [(L m', u'.replacements.val.length, u'.sparse.val.length)]) := by
        rw [hfsEq, hL', hurepl, hspLen']
        obtain ⟨init, lastF, hlastF⟩ := list_exists_append_last hne
        rw [hlastF] at hchain ⊢
        have heq1 : (init ++ [lastF]) ++ [(L m, u.replacements.val.length, u.sparse.val.length)] =
            init ++ [lastF, (L m, u.replacements.val.length, u.sparse.val.length)] := by
          simp [List.append_assoc]
        have heq2 : (init ++ [lastF]) ++ [(L m, u.replacements.val.length, u.sparse.val.length + 1)] =
            init ++ [lastF, (L m, u.replacements.val.length, u.sparse.val.length + 1)] := by
          simp [List.append_assoc]
        rw [heq1, adjacentChain_append_singleton] at hchain
        rw [heq2, adjacentChain_append_singleton]
        have hmonoAll : ∀ fr ∈ init ++ [lastF],
            fr.1 ≤ L m ∧ fr.2.2 ≤ u.sparse.val.length := by
          intro fr hfr
          have hc0 : AdjacentChain (SegmentOK u)
              ((init ++ [lastF]) ++ [(L m, u.replacements.val.length, u.sparse.val.length)]) := by
            rw [heq1, adjacentChain_append_singleton]; exact hchain
          have hm := adjacentChain_mono_to_last hc0 fr hfr
          exact ⟨hm.1, hm.2.2⟩
        have hlift : ∀ (xs : List (Nat × Nat × Nat)),
            (∀ fr ∈ xs, fr.1 ≤ L m ∧ fr.2.2 ≤ u.sparse.val.length) →
            AdjacentChain (SegmentOK u) xs →
            AdjacentChain (SegmentOK u') xs := by
          intro xs hbd hc
          induction xs with
          | nil => trivial
          | cons x xs ih =>
            cases xs with
            | nil => trivial
            | cons y ys =>
              have hx := hbd x (List.mem_cons_self ..)
              refine ⟨⟨hc.1.1, hc.1.2.1, hc.1.2.2.1,
                by rw [hurepl]; exact hc.1.2.2.2.1, ?_⟩,
                ih (fun fr hfr => hbd fr (List.mem_cons_of_mem _ hfr)) hc.2⟩
              intro e he k hk
              rw [hspApp, List.drop_append_of_le_length hx.2, List.mem_append,
                List.mem_singleton] at he
              rcases he with he | rfl
              · exact hc.1.2.2.2.2 e he k hk
              · exact Nat.le_trans hx.1 (hlower k hk)
        refine ⟨hlift _ hmonoAll hchain.1, ?_⟩
        have hlastBd := hmonoAll lastF (by simp)
        rcases hchain.2 with ⟨hdLe, hrLe, hsLe, hreplB, hspB⟩
        refine ⟨hdLe, hrLe, by dsimp only at hsLe ⊢; omega,
          by rw [hurepl]; exact hreplB, ?_⟩
        intro e he k hk
        rw [hspApp, List.drop_append_of_le_length hlastBd.2, List.mem_append,
          List.mem_singleton] at he
        rcases he with he | rfl
        · exact hspB e he k hk
        · exact Nat.le_trans hlastBd.1 (hlower k hk)
      refine ⟨by rw [hid', hurepl]; exact hgeId, hchain', by rw [hfsEq]; exact hlenS, ?_⟩
      intro t hf hs
      rw [hfsEq] at hf
      obtain ⟨h1, h2⟩ := hsnaps t hf hs
      have hspLe : (undoFrames u)[t].2.2 ≤ u.sparse.val.length :=
        (adjacentChain_mono_to_last hchain _ (List.getElem_mem hf)).2.2
      simp only [hfsEq]
      refine ⟨h1, ?_⟩
      rw [← h2]
      have hcancel : replaySparse [(i, old)] m'.sparse.contents.lookup = m.sparse.contents.lookup := by
        let _ := Classical.decEq ingest.Index
        funext q
        simp only [replaySparse, List.foldr_cons, List.foldr_nil]
        by_cases hq : q = i
        · subst hq; simp [hold]
        · rw [Function.update_of_ne hq, hother q hq]
      funext idx
      cases idx with
      | Big k =>
        simp only [replayMap, hspApp, List.drop_append_of_le_length hspLe,
          replaySparse_append, hcancel]
      | Small n =>
        simp only [replayMap, hslot', hurepl]
        split
        · rfl
        · rw [hspApp, List.drop_append_of_le_length hspLe, replaySparse_append, hcancel]
    · -- `u'.sparse = u.sparse` and `m'.sparse.lookup = m.sparse.lookup` everywhere.
      have hlookEq : m'.sparse.contents.lookup = m.sparse.contents.lookup := by
        funext q
        by_cases hq : q = i
        · subst hq; rw [hsame, hold]
        · exact hother q hq
      have hsegEq : ∀ a b, SegmentOK u a b → SegmentOK u' a b := by
        intro a b hs
        exact ⟨hs.1, hs.2.1, hs.2.2.1, by rw [hurepl]; exact hs.2.2.2.1,
          by rw [hspEq]; exact hs.2.2.2.2⟩
      refine ⟨by rw [hid', hurepl]; exact hgeId, ?_, by rw [hfsEq]; exact hlenS, ?_⟩
      · rw [hfsEq, hL', hurepl, hspEq]
        exact adjacentChain_map_segment hsegEq hchain
      · intro t hf hs
        rw [hfsEq] at hf
        obtain ⟨h1, h2⟩ := hsnaps t hf hs
        simp only [hfsEq]
        refine ⟨h1, ?_⟩
        rw [← h2]
        funext idx
        cases idx with
        | Big k => simp [replayMap, hspEq, hlookEq]
        | Small n => simp [replayMap, hslot', hurepl, hspEq, hlookEq]

/-- `parse.IndexMap.insert` preserves `NestedUndoWF m snaps` with unchanged snapshots across all
paths (dense replacement with optional materialization, dense append at `n = L < Usize.max`,
sparse insertion, and `n = L = Usize.max` saturation) and updates `L` to `afterInsert m i`. -/
theorem nested_undo_wf_insert (w64 : System.Platform.numBits = 64)
    {m m' : parse.IndexMap} {i : ingest.Index} {v : Std.U32}
    {snaps : List (Nat × (ingest.Index → Option Std.U32))}
    (hwf : NestedUndoWF m snaps)
    (h : m.insert i v = .ok m') :
    NestedUndoWF m' snaps ∧ L m' = afterInsert m i := by
  have bm : Bounded m := hwf.1
  obtain ⟨bm', hL'⟩ := insert w64 bm h
  refine ⟨?_, hL'⟩
  unfold parse.IndexMap.insert at h
  rcases bind_eq_ok h with ⟨s, hs, h1⟩
  cases s with
  | inl idx1 =>
    dsimp only at h1
    have hidxEq : idx1 = i ∧ ∀ k : Std.U64, i = .Small k → L m ≤ k.val := by
      cases i with
      | Big _ => exact ⟨(Sum.inl.inj (Result.ok_injective hs)).symm, fun _ he => by cases he⟩
      | Small n =>
        obtain ⟨k, conv, eq⟩ := convert w64 n
        obtain ⟨l, hl, val⟩ := len_exact bm
        simp only [conv, Std.bind_ok, hl] at hs
        by_cases hlt : k < l
        · rw [ite_eq_left hlt] at hs
          rcases bind_eq_ok hs with ⟨s1, hs1, hs2⟩
          cases s1 with
          | inr _ => cases Result.ok_injective hs2
          | inl a1 =>
            simp only [lift, Std.bind_ok] at hs2
            cases ha1 : a1.undo with
            | none =>
              rw [ha1] at hs2
              rcases bind_eq_ok hs2 with ⟨_, _, hs3⟩; cases Result.ok_injective hs3
            | some _ =>
              rw [ha1] at hs2
              dsimp only at hs2
              split at hs2
              · rcases bind_eq_ok hs2 with ⟨_, _, hs3⟩
                rcases bind_eq_ok hs3 with ⟨_, _, hs4⟩
                rcases bind_eq_ok hs4 with ⟨_, _, hs5⟩
                cases Result.ok_injective hs5
              · rcases bind_eq_ok hs2 with ⟨_, _, hs3⟩; cases Result.ok_injective hs3
        · rw [ite_eq_right hlt] at hs
          have hge : L m ≤ n.val := by
            have : ¬ k.val < l.val := hlt
            omega
          by_cases heq : k = l
          · rw [ite_eq_left heq] at hs
            split at hs
            · rcases bind_eq_ok hs with ⟨⟨old1, hm1⟩, _, hs2⟩
              cases hm1u : m.undo with
              | none =>
                rw [hm1u] at hs2
                rcases bind_eq_ok hs2 with ⟨_, _, hs3⟩; cases Result.ok_injective hs3
              | some _ =>
                rw [hm1u] at hs2
                cases old1 with
                | none =>
                  simp only [core.option.Option.is_some] at hs2
                  rcases bind_eq_ok hs2 with ⟨_, _, hs3⟩; cases Result.ok_injective hs3
                | some _ =>
                  simp only [core.option.Option.is_some] at hs2
                  rcases bind_eq_ok hs2 with ⟨_, _, hs3⟩
                  rcases bind_eq_ok hs3 with ⟨_, _, hs4⟩
                  cases Result.ok_injective hs4
            · exact ⟨(Sum.inl.inj (Result.ok_injective hs)).symm, fun j hj => by cases hj; exact hge⟩
          · rw [ite_eq_right heq] at hs
            exact ⟨(Sum.inl.inj (Result.ok_injective hs)).symm, fun j hj => by cases hj; exact hge⟩
    rcases hidxEq with ⟨rfl, hlower⟩
    rcases bind_eq_ok h1 with ⟨o, ho, h2⟩
    rcases bind_eq_ok h2 with ⟨uk, hk, h3⟩
    rcases bind_eq_ok h3 with ⟨⟨old, hm⟩, hput, h4⟩
    obtain ⟨hold, _, hother⟩ := hashMap_insert_spec _ ingest.Index.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher eqSpec_ingest_index
      m.sparse hm idx1 v old hput
    cases uk with
    | none =>
      cases Result.ok_injective h4
      have huNone : m.undo = none := by
        unfold core.option.Option.as_ref at ho
        cases Result.ok_injective ho
        cases hu : m.undo with
        | none => rfl
        | some u =>
          rw [hu] at hk
          cases idx1 <;> simp [core.option.Option.map,
            parse.IndexMap.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0IndexUndoIndex.call_once,
            ingest.Index.Insts.CoreCloneClone.clone, lift] at hk
      exact nested_undo_wf_sparse_step hwf bm' rfl rfl hlower hold.symm hother (by simp [huNone])
    | some key =>
      have hkeyEq : key = idx1 := by
        unfold core.option.Option.as_ref at ho
        cases Result.ok_injective ho
        cases hu : m.undo with
        | none => rw [hu] at hk; cases Result.ok_injective hk
        | some u =>
          rw [hu] at hk
          cases idx1 <;> simp [core.option.Option.map,
            parse.IndexMap.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0IndexUndoIndex.call_once,
            ingest.Index.Insts.CoreCloneClone.clone, lift] at hk <;> exact hk.symm
      subst hkeyEq
      cases hu : m.undo with
      | none =>
        rw [hu] at h4
        simp [core.option.Option.as_mut, core.option.Option.unwrapMut0T0] at h4
      | some u =>
        rw [hu] at h4
        simp [core.option.Option.as_mut, core.option.Option.unwrapMut0T0] at h4
        rcases bind_eq_ok h4 with ⟨vs, hpush, h5⟩
        cases Result.ok_injective h5
        exact nested_undo_wf_sparse_step hwf bm' rfl rfl hlower hold.symm hother
          (by simp only [hu]; exact ⟨{ u with sparse := vs }, rfl, rfl, rfl, rfl,
            Or.inl (vec_push_val hpush)⟩)
  | inr im0 =>
    cases Result.ok_injective h1
    cases i with
    | Big _ => cases Result.ok_injective hs
    | Small n =>
      obtain ⟨k, conv, eq⟩ := convert w64 n
      obtain ⟨l, hl, val⟩ := len_exact bm
      simp only [conv, Std.bind_ok, hl] at hs
      by_cases hlt : k < l
      · -- Dense replacement branch (`n.val < L m`).
        rw [ite_eq_left hlt] at hs
        have hnLt : n.val < L m := by have : k.val < l.val := hlt; omega
        rcases bind_eq_ok hs with ⟨s1, hs1, hs⟩
        cases s1 with
        | inr a =>
          cases Sum.inr.inj (Result.ok_injective hs)
          split at hs1
          · simp only [lift, Std.bind_ok] at hs1
            split at hs1
            · cases Sum.inr.inj (Result.ok_injective hs1); exact hwf
            · rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩; cases Result.ok_injective hs1
          · cases Result.ok_injective hs1
        | inl a =>
          have haWF : NestedUndoWF a snaps ∧ a.identity.val ≤ k.val ∧ L a = L m := by
            split at hs1
            · simp only [lift, Std.bind_ok] at hs1
              split at hs1
              · cases Result.ok_injective hs1
              · rcases bind_eq_ok hs1 with ⟨a', hmat, hs1⟩
                cases Sum.inl.inj (Result.ok_injective hs1)
                obtain ⟨_, hLa, hida, _, _⟩ := materialize bm hmat
                exact ⟨nested_undo_wf_materialize hwf hmat, by rw [hida]; exact Nat.zero_le _, hLa⟩
            · rename_i hge
              cases Sum.inl.inj (Result.ok_injective hs1)
              have : ¬ k.val < m.identity.val := hge
              exact ⟨hwf, by omega, rfl⟩
          rcases haWF with ⟨haWF, haIdLe, hLa⟩
          rcases haWF with ⟨ba, haMatch⟩
          have hkLt : k.val < L a := by omega
          have hoffVal : (Std.Usize.wrapping_sub k a.identity).val = k.val - a.identity.val :=
            usize_wrapping_sub_val w64 k a.identity haIdLe
          have hoffLt : k.val - a.identity.val < a.dense.val.length := by unfold L at hkLt; omega
          have hmutSlot : ∀ {cur : Std.U32} {back : Std.U32 → alloc.vec.Vec Std.U32}
              (hmut : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
                a.dense (Std.Usize.wrapping_sub k a.identity) = .ok (cur, back)),
              ∀ u', (∀ j, slot { a with dense := back v, undo := u' } j =
                if j = k.val then some v else slot a j) ∧
                L { a with dense := back v, undo := u' } = L a := by
            intro cur back hmut u'
            simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at hmut
            rcases bind_eq_ok hmut with ⟨x0, hx0, hmut⟩
            cases Result.ok_injective hmut
            have hsetVal : (alloc.vec.Vec.set a.dense (Std.Usize.wrapping_sub k a.identity) v).val =
                a.dense.val.set (k.val - a.identity.val) v := by
              simp [alloc.vec.Vec.set, hoffVal]
            constructor
            · intro j
              unfold slot
              by_cases hj : j < a.identity.val
              · have hne : j ≠ k.val := by omega
                simp [hj, hne]
              · simp only [hj, ↓reduceIte, hsetVal]
                by_cases hjk : j = k.val
                · subst hjk
                  simp [List.getElem?_set_self hoffLt]
                · have hneOff : k.val - a.identity.val ≠ j - a.identity.val := by omega
                  simp [hjk, List.getElem?_set_ne hneOff]
            · simp [L, hsetVal]
          simp only [lift, Std.bind_ok] at hs
          cases hu : a.undo with
          | none =>
            rw [hu] at hs haMatch
            rcases bind_eq_ok hs with ⟨⟨cur, back⟩, hmut, hs⟩
            cases Sum.inr.inj (Result.ok_injective hs)
            exact ⟨bm', by simp [haMatch]⟩
          | some u =>
            rw [hu] at hs haMatch
            rcases haMatch with ⟨hgeId, hchain, hlenS, hsnaps⟩
            dsimp only at hs
            by_cases hkd : k < u.dense
            · rw [ite_eq_left hkd] at hs
              rcases bind_eq_ok hs with ⟨oldVal, hidx, hs⟩
              have holdSlot : slot a k.val = some oldVal := by
                have hget : a.dense.val[k.val - a.identity.val]? = some oldVal := by
                  have h0 := vec_index_ok hidx
                  rwa [hoffVal] at h0
                simp only [slot, show ¬ (k.val < a.identity.val) by omega, ↓reduceIte, hget]
              rcases bind_eq_ok hs with ⟨vr, hpush, hs⟩
              rcases bind_eq_ok hs with ⟨⟨cur, back⟩, hmut, hs⟩
              cases Sum.inr.inj (Result.ok_injective hs)
              have hms := hmutSlot hmut (some { u with replacements := vr })
              exact nested_undo_wf_replace_step ba bm' hms.2 rfl rfl hu
                hgeId hchain hlenS hsnaps haIdLe hkLt hms.1
                (Or.inr ⟨{ u with replacements := vr }, oldVal, rfl, holdSlot, rfl, rfl, rfl,
                  vec_push_val hpush⟩)
            · rw [ite_eq_right hkd] at hs
              rcases bind_eq_ok hs with ⟨⟨cur, back⟩, hmut, hs⟩
              cases Sum.inr.inj (Result.ok_injective hs)
              have hms := hmutSlot hmut (some u)
              have hgeD : u.dense.val ≤ k.val := by
                have : ¬ k.val < u.dense.val := hkd; omega
              exact nested_undo_wf_replace_step ba bm' hms.2 rfl rfl hu
                hgeId hchain hlenS hsnaps haIdLe hkLt hms.1 (Or.inl ⟨rfl, hgeD⟩)
      · -- Dense append branch (`n.val = L m ∧ L m < Usize.max`).
        rw [ite_eq_right hlt] at hs
        by_cases heq : k = l
        · rw [ite_eq_left heq] at hs
          by_cases hneMax : (l != core.num.Usize.MAX) = true
          · simp only [hneMax, ↓reduceIte] at hs
            have hnEq : n.val = L m := by rw [← eq, heq, val]
            have hroom : L m < Usize.max := by
              have hne : l ≠ core.num.Usize.MAX := by simpa [bne_iff_ne] using hneMax
              have hneVal : l.val ≠ Usize.max := fun h => hne (UScalar.eq_of_val_eq h)
              have hle := bm.2.1
              omega
            rcases bind_eq_ok hs with ⟨⟨old, hm⟩, hrem, hs⟩
            obtain ⟨hm', hrem', hmiss, hother⟩ := hashMap_remove_spec _
              ingest.Index.Insts.CoreHashHash
              rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher eqSpec_ingest_index
              m.sparse (.Small n)
            have hpair := Prod.mk.inj (Result.ok_injective (hrem.symm.trans hrem'))
            have holdEq : m.sparse.contents.lookup (.Small n) = old := by
              rw [← hpair.1]
            have hhmEq : hm = hm' := hpair.2
            subst hhmEq
            have hba : ∀ u', Bounded { m with sparse := hm, undo := u' } := by
              intro u'
              refine ⟨bm.1, bm.2.1, separated_iff_lookup.mpr fun j x hx => ?_⟩
              by_cases hj : ingest.Index.Small j = .Small n
              · rw [hj, hmiss] at hx; cases hx
              · rw [hother _ hj] at hx
                exact separated_iff_lookup.mp bm.2.2 j x hx
            have hclear : ∀ u', ClearNext { m with sparse := hm, undo := u' } := by
              intro u'
              apply (clear_iff_lookup (hba u')).mpr
              intro j hj
              have hjn : j = n := UScalar.eq_of_val_eq (by
                change j.val = L m at hj; omega)
              rw [hjn, hmiss]
            cases hu : m.undo with
            | none =>
              rw [hu] at hs
              rcases bind_eq_ok hs with ⟨r, hpf, hs⟩
              cases Sum.inr.inj (Result.ok_injective hs)
              have hmid := nested_undo_wf_sparse_step hwf (hba none) rfl rfl
                (fun j hj => by cases hj; exact hnEq.ge) holdEq hother (by simp [hu])
              exact (nested_undo_wf_push_fresh w64 hmid hroom (hclear none) hpf).1
            | some u =>
              rw [hu] at hs
              cases old with
              | some oldVal =>
                simp only [core.option.Option.is_some] at hs
                rcases bind_eq_ok hs with ⟨vs, hpush, hs⟩
                rcases bind_eq_ok hs with ⟨r, hpf, hs⟩
                cases Sum.inr.inj (Result.ok_injective hs)
                have hmid := nested_undo_wf_sparse_step hwf (hba (some { u with sparse := vs }))
                  rfl rfl (fun j hj => by cases hj; exact hnEq.ge) holdEq hother
                  (by simp only [hu]; exact ⟨{ u with sparse := vs }, rfl, rfl, rfl, rfl,
                    Or.inl (vec_push_val hpush)⟩)
                exact (nested_undo_wf_push_fresh w64 hmid hroom (hclear _) hpf).1
              | none =>
                simp only [core.option.Option.is_some] at hs
                rcases bind_eq_ok hs with ⟨r, hpf, hs⟩
                cases Sum.inr.inj (Result.ok_injective hs)
                have hmid := nested_undo_wf_sparse_step hwf (hba (some u))
                  rfl rfl (fun j hj => by cases hj; exact hnEq.ge) holdEq hother
                  (by simp only [hu]; exact ⟨u, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, hmiss⟩⟩)
                exact (nested_undo_wf_push_fresh w64 hmid hroom (hclear _) hpf).1
          · have hmaxF : (l != core.num.Usize.MAX) = false := Bool.eq_false_iff.mpr hneMax
            simp only [hmaxF, Bool.false_eq_true, ↓reduceIte] at hs
            cases Result.ok_injective hs
        · rw [ite_eq_right heq] at hs
          cases Result.ok_injective hs

/-! ## Section 5: Nested `commit` and `rollback` -/

/-- `parse.IndexMap.commit` pops the innermost checkpoint while retaining the enclosing
checkpoint (if any), even when inner replacements exceed the parent checkpoint's saved length. -/
theorem nested_undo_wf_commit {m m' : parse.IndexMap}
    {snaps : List (Nat × (ingest.Index → Option Std.U32))}
    {top : Nat × (ingest.Index → Option Std.U32)}
    (hwf : NestedUndoWF m (snaps ++ [top]))
    (h : m.commit = .ok m') :
    NestedUndoWF m' snaps ∧ L m' = L m ∧ logicalGet m' = logicalGet m := by
  rcases hwf with ⟨bm, hmatch⟩
  unfold parse.IndexMap.commit at h
  cases hu : m.undo with
  | none =>
    simp only [hu] at hmatch
    have : (snaps ++ [top]).length = 0 := by simp [hmatch]
    simp at this
  | some u =>
    simp only [hu] at hmatch h
    rcases hmatch with ⟨hgeId, hchain, hlenS, hsnaps⟩
    rcases bind_eq_ok h with ⟨⟨o, as_mut_back⟩, hasm, h⟩
    simp only [core.option.Option.as_mut] at hasm
    rcases Prod.mk.inj (Result.ok_injective hasm) with ⟨rfl, rfl⟩
    rcases bind_eq_ok h with ⟨⟨u0, exp_back⟩, hexp, h⟩
    simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
    rcases Prod.mk.inj (Result.ok_injective hexp) with ⟨rfl, rfl⟩
    rcases bind_eq_ok h with ⟨⟨cp, v⟩, hpop, h⟩
    cases hcpList : u.checkpoints.val using List.reverseRecOn with
    | nil =>
      have hpopEq : cp = none ∧ v.val = [] := by
        simp only [alloc.vec.Vec.pop, hcpList] at hpop
        cases Result.ok_injective hpop; exact ⟨rfl, rfl⟩
      rcases hpopEq with ⟨rfl, _⟩
      cases Result.ok_injective h
      have hsnapsNil : snaps = [] := by
        have hfsLen : (undoFrames u).length = 1 := by simp [undoFrames, undoFramesAux, hcpList]
        simp only [List.length_append, List.length_singleton, hfsLen] at hlenS
        exact List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨⟨bm, by simp [hsnapsNil]⟩, rfl, rfl⟩
    | append_singleton init p =>
      rcases p with ⟨pd, pr, ps⟩
      have hpopEq : cp = some (pd, pr, ps) ∧ v.val = init := by
        obtain ⟨h1, h2⟩ := vec_pop_getLast hpop
        rw [hcpList, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton] at h1
        rw [hcpList, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
          List.append_nil] at h2
        exact ⟨h1, h2⟩
      rcases hpopEq with ⟨rfl, hvVal⟩
      cases Result.ok_injective h
      let u' : parse.IndexUndo := { u with dense := pd, checkpoints := v }
      have hfsU : undoFrames u = undoFrames u' ++ [(u.dense.val, pr.val, ps.val)] := by
        simp only [undoFrames, u', hcpList, hvVal, undoFramesAux_append_singleton]
      have hne' : undoFrames u' ≠ [] := undoFrames_ne_nil u'
      obtain ⟨initF, parentF, hparentF⟩ := list_exists_append_last hne'
      have hsegEq : ∀ a b, SegmentOK u a b → SegmentOK u' a b := fun _ _ h => h
      have hchain' : AdjacentChain (SegmentOK u')
          (undoFrames u' ++ [(L m, u'.replacements.val.length, u'.sparse.val.length)]) := by
        rw [hfsU, hparentF] at hchain
        rw [hparentF]
        have heq1 : ((initF ++ [parentF]) ++ [(u.dense.val, pr.val, ps.val)]) ++
            [(L m, u.replacements.val.length, u.sparse.val.length)] =
            initF ++ [parentF, (u.dense.val, pr.val, ps.val),
              (L m, u.replacements.val.length, u.sparse.val.length)] := by
          simp [List.append_assoc]
        have heq2 : (initF ++ [parentF]) ++ [(L m, u'.replacements.val.length, u'.sparse.val.length)] =
            initF ++ [parentF, (L m, u.replacements.val.length, u.sparse.val.length)] := by
          simp [List.append_assoc, u']
        rw [heq1] at hchain
        rw [heq2]
        have hc' := adjacentChain_map_segment hsegEq hchain
        have hstep1 : SegmentOK u' parentF (u.dense.val, pr.val, ps.val) := by
          have ha := adjacentChain_drop_last (by
            have : initF ++ [parentF, (u.dense.val, pr.val, ps.val),
                (L m, u.replacements.val.length, u.sparse.val.length)] =
                (initF ++ [parentF]) ++ [(u.dense.val, pr.val, ps.val),
                  (L m, u.replacements.val.length, u.sparse.val.length)] := by simp [List.append_assoc]
            rw [← this]; exact hc')
          have heq3 : (initF ++ [parentF]) ++ [(u.dense.val, pr.val, ps.val)] =
              initF ++ [parentF, (u.dense.val, pr.val, ps.val)] := by simp [List.append_assoc]
          rw [heq3, adjacentChain_append_singleton] at ha
          exact ha.2
        have hstep2 : SegmentOK u' (u.dense.val, pr.val, ps.val)
            (L m, u.replacements.val.length, u.sparse.val.length) := by
          have : initF ++ [parentF, (u.dense.val, pr.val, ps.val),
              (L m, u.replacements.val.length, u.sparse.val.length)] =
              (initF ++ [parentF]) ++ [(u.dense.val, pr.val, ps.val),
                (L m, u.replacements.val.length, u.sparse.val.length)] := by simp [List.append_assoc]
          rw [this, adjacentChain_append_singleton] at hc'
          exact hc'.2
        exact adjacentChain_merge_last hc'
          ⟨Nat.le_trans hstep1.1 hstep2.1, Nat.le_trans hstep1.2.1 hstep2.2.1,
           Nat.le_trans hstep1.2.2.1 hstep2.2.2.1, hstep2.2.2.2.1, hstep1.2.2.2.2⟩
      have hlenS' : snaps.length = (undoFrames u').length := by
        rw [hfsU] at hlenS
        simp only [List.length_append, List.length_singleton] at hlenS
        omega
      refine ⟨⟨bm, ?_⟩, rfl, rfl⟩
      dsimp only
      refine ⟨hgeId, hchain', hlenS', ?_⟩
      intro t hf hs
      have hfU : t < (undoFrames u).length := by rw [hfsU]; simp; omega
      have hsU : t < (snaps ++ [top]).length := by simp; omega
      have h1 := hsnaps t hfU hsU
      have hgetF : (undoFrames u)[t]'hfU = (undoFrames u')[t]'hf := by
        simp only [hfsU]
        exact List.getElem_append_left hf
      have hgetS : (snaps ++ [top])[t]'hsU = snaps[t]'hs := List.getElem_append_left hs
      rw [hgetF, hgetS] at h1
      simpa [replayMap_with_undo] using h1

/-! ### Rollback Loops (`rollback_loop0` and `rollback_loop1`) -/

private theorem rollback_loop0_spec (w64 : System.Platform.numBits = 64)
    (id : Std.Usize) (repl : Std.Usize) :
    ∀ (v : alloc.vec.Vec Std.U32) (iu : parse.IndexUndo)
      (v' : alloc.vec.Vec Std.U32) (iu' : parse.IndexUndo),
      repl.val ≤ iu.replacements.val.length →
      (∀ p ∈ iu.replacements.val.drop repl.val, id.val ≤ p.1.val ∧ p.1.val < id.val + v.val.length) →
      parse.IndexMap.rollback_loop0 id v iu repl = .ok (v', iu') →
      v'.val.length = v.val.length ∧
      iu'.dense = iu.dense ∧ iu'.checkpoints = iu.checkpoints ∧ iu'.sparse = iu.sparse ∧
      iu'.replacements.val = iu.replacements.val.take repl.val ∧
      ∀ j, id.val ≤ j → j < id.val + v.val.length →
        v'.val[j - id.val]? =
          replayDense (iu.replacements.val.drop repl.val)
            (fun k => if k < id.val then some (identityAt k) else v.val[k - id.val]?) j := by
  partial_induct Kernel.parse.IndexMap.rollback_loop0
  intro loop ih v iu v' iu' hle hbounds h
  dsimp only at h
  by_cases hgt : alloc.vec.Vec.len iu.replacements > repl
  · simp only [hgt, ↓reduceIte] at h
    have hgtNat : repl.val < iu.replacements.val.length := hgt
    have hne : iu.replacements.val ≠ [] := by intro hn; rw [hn, List.length_nil] at hgtNat; omega
    obtain ⟨init, p, hinit⟩ := list_exists_append_last hne
    rcases bind_eq_ok h with ⟨⟨o, vr1⟩, hpop, h1⟩
    have hpopEq : o = some p ∧ vr1.val = init := by
      obtain ⟨h1p, h2p⟩ := vec_pop_getLast hpop
      rw [hinit, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton] at h1p
      rw [hinit, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
        List.append_nil] at h2p
      exact ⟨h1p, h2p⟩
    rcases hpopEq with ⟨rfl, hvr1⟩
    rcases bind_eq_ok h1 with ⟨⟨n, val⟩, hunw, h2⟩
    have hpEq : p = (n, val) := Result.ok_injective hunw
    subst hpEq
    rcases bind_eq_ok h2 with ⟨i2, hi2, h3⟩
    simp only [lift] at hi2; cases Result.ok_injective hi2
    rcases bind_eq_ok h3 with ⟨⟨_, back⟩, hmut, h4⟩
    have hpMem : (n, val) ∈ iu.replacements.val.drop repl.val := by
      rw [hinit, List.drop_append_of_le_length (by rw [hinit, List.length_append, List.length_singleton] at hgtNat; omega)]
      simp
    have hpB := hbounds (n, val) hpMem
    have hi2Val : (Std.Usize.wrapping_sub n id).val = n.val - id.val :=
      usize_wrapping_sub_val w64 n id hpB.1
    have hset : (back val).val = v.val.set (n.val - id.val) val := by
      simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at hmut
      rcases bind_eq_ok hmut with ⟨_, _, hmut⟩
      cases Result.ok_injective hmut
      simp [alloc.vec.Vec.set, hi2Val]
    have hinitLen : repl.val ≤ init.length := by
      rw [hinit, List.length_append, List.length_singleton] at hgtNat; omega
    have hrec := ih (back val) { iu with replacements := vr1 } v' iu'
      (by rw [hvr1]; exact hinitLen)
      (fun q hq => by
        rw [hset, List.length_set]
        apply hbounds q
        rw [hinit, List.drop_append_of_le_length hinitLen, List.mem_append]
        exact Or.inl (by rwa [← hvr1]))
      h4
    rcases hrec with ⟨hlen', hd', hcp', hsp', hrepl', hget'⟩
    refine ⟨by rw [hlen', hset, List.length_set], hd', hcp', hsp', ?_, ?_⟩
    · rw [hrepl', hvr1, hinit, List.take_append_of_le_length hinitLen]
    · intro j hjGe hjLt
      rw [hget' j hjGe (by rw [hset, List.length_set]; exact hjLt), hvr1,
        hinit, List.drop_append_of_le_length hinitLen, replayDense_append]
      apply replayDense_congr_pointwise
      simp only [replayDense, List.foldr_cons, List.foldr_nil, show ¬ (j < id.val) by omega,
        ↓reduceIte, hset]
      by_cases hjn : j = n.val
      · rw [hjn]
        simp [List.getElem?_set_self (show n.val - id.val < v.val.length by omega)]
      · have hnGe : id.val ≤ n.val := hpB.1
        have hneSub : n.val - id.val ≠ j - id.val := by omega
        rw [Function.update_of_ne hjn, List.getElem?_set_ne hneSub]
        simp [show ¬ (j < id.val) by omega]
  · simp only [hgt, ↓reduceIte] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    have heqLen : repl.val = iu.replacements.val.length := by
      have : ¬ repl.val < iu.replacements.val.length := hgt; omega
    refine ⟨rfl, rfl, rfl, rfl, by simp [heqLen], ?_⟩
    intro j hjGe _
    simp [heqLen, replayDense, show ¬ (j < id.val) by omega]

private theorem rollback_loop1_spec (sp : Std.Usize) :
    ∀ (hm : std.collections.hash.map.HashMap ingest.Index Std.U32
        rustc_hash.FxBuildHasher alloc.alloc.Global)
      (iu : parse.IndexUndo)
      (hm' : std.collections.hash.map.HashMap ingest.Index Std.U32
        rustc_hash.FxBuildHasher alloc.alloc.Global)
      (iu' : parse.IndexUndo),
      sp.val ≤ iu.sparse.val.length →
      parse.IndexMap.rollback_loop1 hm iu sp = .ok (hm', iu') →
      iu'.dense = iu.dense ∧ iu'.checkpoints = iu.checkpoints ∧
      iu'.replacements = iu.replacements ∧
      iu'.sparse.val = iu.sparse.val.take sp.val ∧
      hm'.contents.lookup = replaySparse (iu.sparse.val.drop sp.val) hm.contents.lookup := by
  partial_induct Kernel.parse.IndexMap.rollback_loop1
  intro loop ih hm iu hm' iu' hle h
  dsimp only at h
  by_cases hgt : alloc.vec.Vec.len iu.sparse > sp
  · simp only [hgt, ↓reduceIte] at h
    have hgtNat : sp.val < iu.sparse.val.length := hgt
    have hne : iu.sparse.val ≠ [] := by intro hn; rw [hn, List.length_nil] at hgtNat; omega
    obtain ⟨init, e, hinit⟩ := list_exists_append_last hne
    rcases bind_eq_ok h with ⟨⟨o, vs1⟩, hpop, h1⟩
    have hpopEq : o = some e ∧ vs1.val = init := by
      obtain ⟨h1p, h2p⟩ := vec_pop_getLast hpop
      rw [hinit, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton] at h1p
      rw [hinit, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
        List.append_nil] at h2p
      exact ⟨h1p, h2p⟩
    rcases hpopEq with ⟨rfl, hvs1⟩
    rcases bind_eq_ok h1 with ⟨⟨key, old⟩, hunw, h2⟩
    have heEq : e = (key, old) := Result.ok_injective hunw
    subst heEq
    have hinitLen : sp.val ≤ init.length := by
      rw [hinit, List.length_append, List.length_singleton] at hgtNat; omega
    cases old with
    | none =>
      rcases bind_eq_ok h2 with ⟨⟨_, hm1⟩, hrem, h3⟩
      obtain ⟨hm1', hrem', hmiss, hother⟩ := hashMap_remove_spec _
        ingest.Index.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher eqSpec_ingest_index
        hm key
      have hhm1Eq : hm1 = hm1' := (Prod.mk.inj (Result.ok_injective (hrem.symm.trans hrem'))).2
      subst hhm1Eq
      have hrec := ih hm1 { iu with sparse := vs1 } hm' iu' (by rw [hvs1]; exact hinitLen) h3
      rcases hrec with ⟨hd', hcp', hr', hsp', hlook'⟩
      refine ⟨hd', hcp', hr', by rw [hsp', hvs1, hinit, List.take_append_of_le_length hinitLen], ?_⟩
      rw [hlook', hvs1, hinit, List.drop_append_of_le_length hinitLen, replaySparse_append]
      congr 1
      let _ := Classical.decEq ingest.Index
      funext q
      simp only [replaySparse, List.foldr_cons, List.foldr_nil]
      by_cases hq : q = key
      · subst hq; simp [hmiss]
      · rw [Function.update_of_ne hq, hother q hq]
    | some val =>
      rcases bind_eq_ok h2 with ⟨⟨_, hm1⟩, hput, h3⟩
      obtain ⟨_, hhit, hother⟩ := hashMap_insert_spec _
        ingest.Index.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher eqSpec_ingest_index
        hm hm1 key val _ hput
      have hrec := ih hm1 { iu with sparse := vs1 } hm' iu' (by rw [hvs1]; exact hinitLen) h3
      rcases hrec with ⟨hd', hcp', hr', hsp', hlook'⟩
      refine ⟨hd', hcp', hr', by rw [hsp', hvs1, hinit, List.take_append_of_le_length hinitLen], ?_⟩
      rw [hlook', hvs1, hinit, List.drop_append_of_le_length hinitLen, replaySparse_append]
      congr 1
      let _ := Classical.decEq ingest.Index
      funext q
      simp only [replaySparse, List.foldr_cons, List.foldr_nil]
      by_cases hq : q = key
      · subst hq; simp [hhit]
      · rw [Function.update_of_ne hq, hother q hq]
  · simp only [hgt, ↓reduceIte] at h
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    have heqLen : sp.val = iu.sparse.val.length := by
      have : ¬ sp.val < iu.sparse.val.length := hgt; omega
    exact ⟨rfl, rfl, rfl, by simp [heqLen], by simp [heqLen, replaySparse]⟩

/-- `parse.IndexMap.rollback` restores `Bounded m'`, exact logical length `L m' = savedLen`,
exact logical map `logicalGet m' = savedMap` (even when a materialized prefix stays materialized),
and `NestedUndoWF m' snaps` for all enclosing checkpoints. -/
theorem nested_undo_wf_rollback (w64 : System.Platform.numBits = 64)
    {m m' : parse.IndexMap}
    {snaps : List (Nat × (ingest.Index → Option Std.U32))}
    {savedLen : Nat} {savedMap : ingest.Index → Option Std.U32}
    (hwf : NestedUndoWF m (snaps ++ [(savedLen, savedMap)]))
    (h : m.rollback = .ok m') :
    Bounded m' ∧ L m' = savedLen ∧ logicalGet m' = savedMap ∧ NestedUndoWF m' snaps := by
  rcases hwf with ⟨bm, hmatch⟩
  unfold parse.IndexMap.rollback at h
  cases hu : m.undo with
  | none =>
    simp only [hu] at hmatch
    have : (snaps ++ [(savedLen, savedMap)]).length = 0 := by simp [hmatch]
    simp at this
  | some u =>
    simp only [hu] at hmatch h
    rcases hmatch with ⟨hgeId, hchain, hlenS, hsnaps⟩
    rcases bind_eq_ok h with ⟨⟨o, as_mut_back⟩, hasm, h⟩
    simp only [core.option.Option.as_mut] at hasm
    rcases Prod.mk.inj (Result.ok_injective hasm) with ⟨rfl, rfl⟩
    rcases bind_eq_ok h with ⟨⟨u0, exp_back⟩, hexp, h⟩
    simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
    rcases Prod.mk.inj (Result.ok_injective hexp) with ⟨rfl, rfl⟩
    rcases bind_eq_ok h with ⟨⟨cp, v⟩, hpop, h⟩
    rcases bind_eq_ok h with ⟨⟨pd, repl, sp⟩, hunw, h⟩
    simp only [lift, core.option.Option.unwrap_or] at hunw
    -- Identify the popped top frame `(u.dense.val, repl.val, sp.val)` from `undoFrames u`.
    have htopFrame :
        (cp = none → v.val = [] ∧ repl = 0#usize ∧ sp = 0#usize ∧
          undoFrames u = [(u.dense.val, 0, 0)]) ∧
        (∀ pd0 r0 s0, cp = some (pd0, r0, s0) →
          pd = pd0 ∧ repl = r0 ∧ sp = s0 ∧
          undoFrames u =
            undoFramesAux v.val 0 0 pd0.val ++ [(u.dense.val, r0.val, s0.val)]) := by
      cases hcpList : u.checkpoints.val using List.reverseRecOn with
      | nil =>
        obtain ⟨h1, h2⟩ := vec_pop_getLast hpop
        rw [hcpList, List.getLast?_nil] at h1
        rw [hcpList, List.dropLast_nil] at h2
        subst h1
        simp only at hunw
        rcases Prod.mk.inj (Result.ok_injective hunw) with ⟨-, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        exact ⟨fun _ => ⟨h2, rfl, rfl, by simp [undoFrames, undoFramesAux, hcpList]⟩,
          fun _ _ _ hc => by cases hc⟩
      | append_singleton init p =>
        rcases p with ⟨pd0, r0, s0⟩
        obtain ⟨h1, h2⟩ := vec_pop_getLast hpop
        rw [hcpList, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton] at h1
        rw [hcpList, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
          List.append_nil] at h2
        subst h1
        simp only at hunw
        rcases Prod.mk.inj (Result.ok_injective hunw) with ⟨rfl, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        refine ⟨(fun hc => by cases hc), fun a b c hc => ?_⟩
        cases Option.some.inj hc
        refine ⟨rfl, rfl, rfl, ?_⟩
        simp only [undoFrames, hcpList, h2, undoFramesAux_append_singleton]
    have hne : undoFrames u ≠ [] := undoFrames_ne_nil u
    have htopIsLast : (undoFrames u).getLast hne = (u.dense.val, repl.val, sp.val) := by
      cases hcp : cp with
      | none =>
        rcases htopFrame.1 hcp with ⟨_, rfl, rfl, hfs⟩
        simp [hfs]
      | some t =>
        rcases t with ⟨pd0, r0, s0⟩
        rcases htopFrame.2 pd0 r0 s0 hcp with ⟨rfl, rfl, rfl, hfs⟩
        simp [hfs]
    have htopMem : (u.dense.val, repl.val, sp.val) ∈ undoFrames u := by
      rw [← htopIsLast]; exact List.getLast_mem hne
    have htopMono := adjacentChain_mono_to_last hchain _ htopMem
    have htopSpLower := adjacentChain_mem_sparse_lower hchain _ htopMem
    have hreplLt : ∀ p ∈ u.replacements.val, p.1.val < L m := by
      have hr := adjacentChain_repl_lt_last hne hchain
      simpa [List.take_length] using hr
    -- Evaluate `rollback_loop0`, truncation, and `rollback_loop1`.
    rcases bind_eq_ok h with ⟨⟨v1, iu⟩, hloop0, h⟩
    rcases rollback_loop0_spec w64 m.identity repl m.dense { u with checkpoints := v } v1 iu
      htopMono.2.1
      (fun p hp => ⟨hgeId p (List.mem_of_mem_drop hp), hreplLt p (List.mem_of_mem_drop hp)⟩)
      hloop0 with ⟨hv1Len, hiud, hiucp, hiusp, hiurepl, hv1Get⟩
    rcases bind_eq_ok h with ⟨⟨id', v2⟩, htrunc, h⟩
    rcases bind_eq_ok h with ⟨⟨hm, iu1⟩, hloop1, h⟩
    rcases rollback_loop1_spec sp m.sparse iu hm iu1 (by rw [hiusp]; exact htopMono.2.2) hloop1 with
      ⟨hiu1d, hiu1cp, hiu1repl, hiu1sp, hhmLook⟩
    -- Determine `m'` fields from `if cp.is_some`.
    have hm'Fields : m'.identity = id' ∧ m'.dense = v2 ∧ m'.sparse = hm ∧
        (cp = none → m'.undo = none) ∧
        (∀ pd0 r0 s0, cp = some (pd0, r0, s0) → m'.undo = some { iu1 with dense := pd0 }) := by
      cases hcp : cp with
      | none =>
        simp only [hcp, core.option.Option.is_some] at h
        cases Result.ok_injective h
        exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ _ hc => by cases hc⟩
      | some t =>
        rcases t with ⟨pd0, r0, s0⟩
        have hpdEq : pd = pd0 := (htopFrame.2 pd0 r0 s0 hcp).1
        simp only [hcp, core.option.Option.is_some] at h
        cases Result.ok_injective h
        refine ⟨rfl, rfl, rfl, (fun hc => by cases hc), fun a b c hc => ?_⟩
        have htEq := Option.some.inj hc
        rcases Prod.mk.inj htEq with ⟨rfl, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        rw [hpdEq]; rfl
    -- Apply `IndexBounds.truncate` to get `L m' = u.dense.val`, `id' ≤ m.identity`, and `Bounded m'`.
    have htrCond : if u.dense.val ≤ m.identity.val then m'.identity = u.dense ∧ m'.dense.val = []
        else m'.identity = m.identity ∧ m'.dense.val = v1.val.take (u.dense.val - m.identity.val) := by
      by_cases hleId : u.dense ≤ m.identity
      · have hleNat : u.dense.val ≤ m.identity.val := hleId
        simp only [hleId, ↓reduceIte] at htrunc
        rcases bind_eq_ok htrunc with ⟨v3, hclr, htrunc⟩
        simp only [alloc.vec.Vec.clear] at hclr
        cases Result.ok_injective hclr
        rcases Prod.mk.inj (Result.ok_injective htrunc) with ⟨rfl, rfl⟩
        simp [hleNat, hm'Fields.1, hm'Fields.2.1, alloc.vec.Vec.new]
      · have hgtNat : ¬ u.dense.val ≤ m.identity.val := hleId
        simp only [hleId, ↓reduceIte] at htrunc
        rcases bind_eq_ok htrunc with ⟨i1, hi1, htrunc⟩
        simp only [lift] at hi1; cases Result.ok_injective hi1
        rcases bind_eq_ok htrunc with ⟨v3, htr, htrunc⟩
        simp only [alloc.vec.Vec.truncate] at htr
        cases Result.ok_injective htr
        rcases Prod.mk.inj (Result.ok_injective htrunc) with ⟨rfl, rfl⟩
        have hi1Val : (Std.Usize.wrapping_sub u.dense m.identity).val = u.dense.val - m.identity.val :=
          usize_wrapping_sub_val w64 u.dense m.identity (by omega)
        simp [hgtNat, hm'Fields.1, hm'Fields.2.1, alloc.vec.Vec.from_val, hi1Val]
    have hspLower' : ∀ (k : Std.U64) (x : Std.U32),
        m'.sparse.contents.lookup (.Small k) = some x → u.dense.val ≤ k.val := by
      rw [hm'Fields.2.2.1, hhmLook, hiusp]
      exact replaySparse_lower_bound (u.sparse.val.drop sp.val)
        (fun k x hx => Nat.le_trans htopMono.1 (separated_iff_lookup.mp bm.2.2 k x hx))
        htopSpLower
    obtain ⟨hL', hidLe', bm'⟩ := truncate bm.1 htopMono.1 bm.2.1 hv1Len hspLower' htrCond
    -- Prove slot agreement below `u.dense.val` (covering both truncation branches, including materialized `id = 0`).
    have hslotEq : ∀ j, j < u.dense.val →
        slot m' j = replayDense (u.replacements.val.drop repl.val) (slot m) j := by
      intro j hj
      by_cases hleNat : u.dense.val ≤ m.identity.val
      · simp only [hleNat, ↓reduceIte] at htrCond
        have hjId : j < m.identity.val := by omega
        have hfix : replayDense (u.replacements.val.drop repl.val) (slot m) j = slot m j :=
          replayDense_unchanged_of_forall_ne _ _ fun p hp => by
            have := hgeId p (List.mem_of_mem_drop hp); omega
        rw [hfix]
        simp only [slot, htrCond.1, hj, hjId, ↓reduceIte]
      · simp only [hleNat, ↓reduceIte] at htrCond
        by_cases hjId : j < m.identity.val
        · have hfix : replayDense (u.replacements.val.drop repl.val) (slot m) j = slot m j :=
            replayDense_unchanged_of_forall_ne _ _ fun p hp => by
              have := hgeId p (List.mem_of_mem_drop hp); omega
          rw [hfix]
          simp only [slot, htrCond.1, hjId, ↓reduceIte]
        · have hjGe : m.identity.val ≤ j := by omega
          have hjLt : j < m.identity.val + m.dense.val.length := Nat.lt_of_lt_of_le hj htopMono.1
          simp only [slot, htrCond.1, hjId, ↓reduceIte, htrCond.2,
            List.getElem?_take_of_lt (show j - m.identity.val < u.dense.val - m.identity.val by omega)]
          exact hv1Get j hjGe hjLt
    -- Match the top snapshot `(savedLen, savedMap)`.
    have htopIdxF : (undoFrames u).length - 1 < (undoFrames u).length := by
      cases hne0 : undoFrames u with
      | nil => exact absurd hne0 hne
      | cons _ _ => simp
    have htopIdxS : (undoFrames u).length - 1 < (snaps ++ [(savedLen, savedMap)]).length := by
      rw [hlenS]; exact htopIdxF
    have htopSnap := hsnaps ((undoFrames u).length - 1) htopIdxF htopIdxS
    have htopGetF : (undoFrames u)[(undoFrames u).length - 1]'htopIdxF =
        (u.dense.val, repl.val, sp.val) := by
      rw [← htopIsLast, List.getLast_eq_getElem]
    have htopGetS : (snaps ++ [(savedLen, savedMap)])[(undoFrames u).length - 1]'htopIdxS =
        (savedLen, savedMap) := by
      have hlenEq : (undoFrames u).length - 1 = snaps.length := by
        simp only [List.length_append, List.length_singleton] at hlenS; omega
      simp [hlenEq]
    rw [htopGetF, htopGetS] at htopSnap
    dsimp only at htopSnap
    rcases htopSnap with ⟨hsavedLenEq, hsavedMapEq⟩
    have hlogEq : logicalGet m' = savedMap := by
      rw [← hsavedMapEq]
      funext idx
      cases idx with
      | Big k => simp [logicalGet, replayMap, hm'Fields.2.2.1, hhmLook, hiusp]
      | Small n =>
        simp only [logicalGet, replayMap, hL']
        split
        · rename_i hlt; exact hslotEq n.val hlt
        · simp [hm'Fields.2.2.1, hhmLook, hiusp]
    -- Re-establish `NestedUndoWF m' snaps` for all enclosing checkpoints.
    have hnested' : NestedUndoWF m' snaps := by
      cases hcp : cp with
      | none =>
        rcases htopFrame.1 hcp with ⟨_, _, _, hfs⟩
        have hsnapsNil : snaps = [] := by
          simp only [hfs, List.length_singleton, List.length_append] at hlenS
          exact List.eq_nil_of_length_eq_zero (by omega)
        exact ⟨bm', by rw [hm'Fields.2.2.2.1 hcp, hsnapsNil]⟩
      | some t =>
        rcases t with ⟨pd0, r0, s0⟩
        rcases htopFrame.2 pd0 r0 s0 hcp with ⟨hpdE, hrE, hsE, hfsU⟩
        subst hpdE; subst hrE; subst hsE
        let u' : parse.IndexUndo := { iu1 with dense := pd }
        have hu'Eq : m'.undo = some u' := hm'Fields.2.2.2.2 pd repl sp hcp
        have hu'Repl : u'.replacements.val = u.replacements.val.take repl.val := by
          simp [u', hiu1repl, hiurepl]
        have hu'Sp : u'.sparse.val = u.sparse.val.take sp.val := by
          simp [u', hiu1sp, hiusp]
        have hu'Cp : u'.checkpoints = v := by simp [u', hiu1cp, hiucp]
        have hfs' : undoFrames u' = undoFramesAux v.val 0 0 pd.val := by
          rw [undoFrames, hu'Cp]
        have hlenS' : snaps.length = (undoFrames u').length := by
          rw [hfsU, ← hfs'] at hlenS
          simp only [List.length_append, List.length_singleton] at hlenS
          omega
        have hgeId' : ∀ p ∈ u'.replacements.val, m'.identity.val ≤ p.1.val := by
          intro p hp
          rw [hu'Repl] at hp
          exact Nat.le_trans hidLe' (hgeId p (List.mem_of_mem_take hp))
        have hchainPrefix : AdjacentChain (SegmentOK u)
            (undoFrames u' ++ [(u.dense.val, repl.val, sp.val)]) := by
          rw [hfsU, ← hfs'] at hchain
          have hne' : undoFrames u' ≠ [] := undoFrames_ne_nil u'
          obtain ⟨initF, lastF, hlastF⟩ := list_exists_append_last hne'
          rw [hlastF] at hchain ⊢
          have heq1 : ((initF ++ [lastF]) ++ [(u.dense.val, repl.val, sp.val)]) ++
              [(L m, u.replacements.val.length, u.sparse.val.length)] =
              (initF ++ [lastF]) ++ [(u.dense.val, repl.val, sp.val),
                (L m, u.replacements.val.length, u.sparse.val.length)] := by
            simp [List.append_assoc]
          rw [heq1] at hchain
          exact adjacentChain_drop_last hchain
        have hchain' : AdjacentChain (SegmentOK u')
            (undoFrames u' ++ [(L m', u'.replacements.val.length, u'.sparse.val.length)]) := by
          have hrLen' : u'.replacements.val.length = repl.val := by
            rw [hu'Repl, List.length_take, Nat.min_eq_left htopMono.2.1]
          have hsLen' : u'.sparse.val.length = sp.val := by
            rw [hu'Sp, List.length_take, Nat.min_eq_left htopMono.2.2]
          rw [hL', hrLen', hsLen']
          have hbdPrefix : ∀ fr ∈ undoFrames u', fr.2.1 ≤ repl.val ∧ fr.2.2 ≤ sp.val := by
            intro fr hfr
            have hm := adjacentChain_mono_to_last hchainPrefix fr hfr
            exact ⟨hm.2.1, hm.2.2⟩
          have hlift : ∀ (xs : List (Nat × Nat × Nat)),
              (∀ fr ∈ xs, fr.2.1 ≤ repl.val ∧ fr.2.2 ≤ sp.val) →
              AdjacentChain (SegmentOK u) xs →
              AdjacentChain (SegmentOK u') xs := by
            intro xs hbd hc
            induction xs with
            | nil => trivial
            | cons x xs ih =>
              cases xs with
              | nil => trivial
              | cons y ys =>
                have hy := hbd y (by simp)
                refine ⟨⟨hc.1.1, hc.1.2.1, hc.1.2.2.1, ?_, ?_⟩,
                  ih (fun fr hfr => hbd fr (List.mem_cons_of_mem _ hfr)) hc.2⟩
                · intro p hp
                  rw [hu'Repl, List.take_take, Nat.min_eq_left hy.1] at hp
                  exact hc.1.2.2.2.1 p hp
                · intro e he k hk
                  rw [hu'Sp] at he
                  have hmem : e ∈ u.sparse.val.drop x.2.2 := by
                    rw [List.drop_take] at he
                    exact List.mem_of_mem_take he
                  exact hc.1.2.2.2.2 e hmem k hk
          exact hlift _ (fun fr hfr => by
            rcases List.mem_append.mp hfr with h1 | h2
            · exact hbdPrefix fr h1
            · simp only [List.mem_singleton] at h2; subst h2; exact ⟨Nat.le_refl _, Nat.le_refl _⟩)
            hchainPrefix
        refine ⟨bm', ?_⟩
        rw [hu'Eq]
        refine ⟨hgeId', hchain', hlenS', ?_⟩
        intro t hf hs
        have hfU : t < (undoFrames u).length := by rw [hfsU, ← hfs']; simp; omega
        have hsU : t < (snaps ++ [(savedLen, savedMap)]).length := by simp; omega
        have h1 := hsnaps t hfU hsU
        have hgetF : (undoFrames u)[t]'hfU = (undoFrames u')[t]'hf := by
          simp [hfsU, ← hfs', List.getElem_append_left hf]
        have hgetS : (snaps ++ [(savedLen, savedMap)])[t]'hsU = snaps[t]'hs :=
          List.getElem_append_left hs
        rw [hgetF, hgetS] at h1
        have hfrMono := adjacentChain_mono_to_last hchainPrefix _ (List.getElem_mem hf)
        refine ⟨h1.1, ?_⟩
        rw [← h1.2]
        have hreplSplit : u.replacements.val.drop (undoFrames u')[t].2.1 =
            (u.replacements.val.take repl.val).drop (undoFrames u')[t].2.1 ++
              u.replacements.val.drop repl.val := by
          have h := List.take_append_drop repl.val u.replacements.val
          have hlenTake : (u.replacements.val.take repl.val).length = repl.val := by
            rw [List.length_take, Nat.min_eq_left htopMono.2.1]
          conv_lhs => rw [← h]
          rw [List.drop_append_of_le_length (by rw [hlenTake]; exact hfrMono.2.1)]
        have hspSplit : u.sparse.val.drop (undoFrames u')[t].2.2 =
            (u.sparse.val.take sp.val).drop (undoFrames u')[t].2.2 ++
              u.sparse.val.drop sp.val := by
          have h := List.take_append_drop sp.val u.sparse.val
          have hlenTake : (u.sparse.val.take sp.val).length = sp.val := by
            rw [List.length_take, Nat.min_eq_left htopMono.2.2]
          conv_lhs => rw [← h]
          rw [List.drop_append_of_le_length (by rw [hlenTake]; exact hfrMono.2.2)]
        funext idx
        cases idx with
        | Big k =>
          simp only [replayMap, hu'Sp, hm'Fields.2.2.1, hhmLook, hiusp,
            hspSplit, replaySparse_append]
        | Small n =>
          simp only [replayMap, hu'Repl, hu'Sp, hm'Fields.2.2.1, hhmLook, hiusp]
          split
          · rename_i hlt
            rw [hreplSplit, replayDense_append]
            exact replayDense_congr_pointwise _ (hslotEq n.val (Nat.lt_of_lt_of_le hlt hfrMono.1))
          · rw [hspSplit, replaySparse_append]
    exact ⟨bm', by rw [hL', hsavedLenEq], hlogEq, hnested'⟩

/-! ## Section 6: Control — Raw-Map Nested Commit Retaining Replacement Above Parent Cut -/

/-- Raw-map nested-commit counterexample control (normal-return implication, not a constructed
execution): assuming normal returns of `default`, seeding `(Small 0, 0)` (`L = 1`), outer
`begin` (`savedLen = 1`), appending `(Small 1, 1)` (`L = 2`), inner `begin` (`savedLen = 2`),
replacing `Small 1` with `2`, and inner `commit`, the resulting map `m6` has `u.dense = 1#usize`
together with some replacement entry `p ∈ u.replacements.val` satisfying `¬ (p.1.val < u.dense.val)`,
explicitly violating the single-level invariant `∀ p ∈ u.replacements, p.1 < u.dense`.
(Concretely on this trace, replacing slot `1` logs `(1#usize, 1#u32)`, though the theorem statement
itself asserts only the existence of a violating entry `p` rather than pinning its exact old value.)
Nevertheless `NestedUndoWF m6 [(1, logicalGet m1)]` holds, and any normal return of
`m6.rollback` restores `Bounded m7`, `L m7 = 1`, and `logicalGet m7 = logicalGet m1`. -/
theorem control_nested_commit_above_parent_cut_then_rollback
    (w64 : System.Platform.numBits = 64)
    {m0 m1 m2 m3 m4 m5 m6 : parse.IndexMap}
    (hdef : parse.IndexMap.Insts.CoreDefaultDefault.default = .ok m0)
    (hseed : m0.insert (.Small 0#u64) 0#u32 = .ok m1)
    (hbeg1 : m1.begin = .ok m2)
    (happ : m2.insert (.Small 1#u64) 1#u32 = .ok m3)
    (hbeg2 : m3.begin = .ok m4)
    (hrep : m4.insert (.Small 1#u64) 2#u32 = .ok m5)
    (hcom : m5.commit = .ok m6) :
    (∃ u, m6.undo = some u ∧ u.dense = 1#usize ∧
      ∃ p ∈ u.replacements.val, ¬ (p.1.val < u.dense.val)) ∧
    NestedUndoWF m6 [(1, logicalGet m1)] ∧
    ∀ {m7}, m6.rollback = .ok m7 →
      Bounded m7 ∧ L m7 = 1 ∧ logicalGet m7 = logicalGet m1 ∧ NestedUndoWF m7 [] := by
  obtain ⟨hwf0, hL0⟩ := nested_undo_wf_default hdef
  obtain ⟨hwf1, hL1⟩ := nested_undo_wf_insert w64 hwf0 hseed
  have hmax64 : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, w64]
  have hL1Eq : L m1 = 1 := by
    have hroom : L m0 < Usize.max := by omega
    rw [afterInsert, ite_eq_left ⟨by simp [hL0], hroom⟩, hL0] at hL1
    exact hL1
  have hwf2 : NestedUndoWF m2 [(1, logicalGet m1)] := by
    simpa [hL1Eq] using nested_undo_wf_begin hwf1 hbeg1
  obtain ⟨hwf3, hL3⟩ := nested_undo_wf_insert w64 hwf2 happ
  have hL2Eq : L m2 = 1 := by
    unfold parse.IndexMap.begin at hbeg1
    rcases bind_eq_ok hbeg1 with ⟨_, _, hbeg1⟩
    cases hu : m1.undo with
    | none =>
      rw [hu] at hbeg1; rcases bind_eq_ok hbeg1 with ⟨_, _, hbeg1⟩
      cases Result.ok_injective hbeg1; exact hL1Eq
    | some _ =>
      rw [hu] at hbeg1; rcases bind_eq_ok hbeg1 with ⟨_, _, hbeg1⟩
      cases Result.ok_injective hbeg1; exact hL1Eq
  have hL3Eq : L m3 = 2 := by
    have hroom : L m2 < Usize.max := by omega
    rw [afterInsert, ite_eq_left ⟨by simp [hL2Eq], hroom⟩, hL2Eq] at hL3
    exact hL3
  have hwf4 : NestedUndoWF m4 [(1, logicalGet m1), (2, logicalGet m3)] := by
    simpa [hL3Eq] using nested_undo_wf_begin hwf3 hbeg2
  obtain ⟨hwf5, _⟩ := nested_undo_wf_insert w64 hwf4 hrep
  obtain ⟨hwf6, _, _⟩ := nested_undo_wf_commit (snaps := [(1, logicalGet m1)])
    (top := (2, logicalGet m3)) hwf5 hcom
  -- Directly verify the replacement `(1#usize, 1#u32)` sits at `u.dense = 1#usize` after `hcom`.
  have hwitness : ∃ u, m6.undo = some u ∧ u.dense = 1#usize ∧
      ∃ p ∈ u.replacements.val, ¬ (p.1.val < u.dense.val) := by
    have hm1Undo : m1.undo = none := by
      cases hu1 : m1.undo with
      | none => rfl
      | some u =>
        exfalso
        have hlen := hwf1.2
        simp only [hu1] at hlen
        have hfsLen := undoFramesAux_length u.checkpoints.val 0 0 u.dense.val
        have hEq := hlen.2.2.1
        rw [undoFrames, hfsLen] at hEq
        simp at hEq
    have hm2Undo : ∃ u2, m2.undo = some u2 ∧ u2.dense = 1#usize ∧ u2.checkpoints.val = [] := by
      unfold parse.IndexMap.begin at hbeg1
      rcases bind_eq_ok hbeg1 with ⟨len1, hlen1, hbeg1⟩
      have hlen1Eq : len1 = 1#usize := UScalar.eq_of_val_eq ((len_value hwf1.1 hlen1).trans hL1Eq)
      rw [hm1Undo] at hbeg1
      rcases bind_eq_ok hbeg1 with ⟨iu, hiu, hbeg1⟩
      cases Result.ok_injective hbeg1
      unfold parse.IndexUndo.Insts.CoreDefaultDefault.default at hiu
      rcases bind_eq_ok hiu with ⟨_, _, hiu⟩
      rcases bind_eq_ok hiu with ⟨_, _, hiu⟩
      rcases bind_eq_ok hiu with ⟨vc, hvc, hiu⟩
      cases Result.ok_injective hiu
      unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hvc
      cases Result.ok_injective hvc
      exact ⟨_, rfl, hlen1Eq, rfl⟩
    rcases hm2Undo with ⟨u2, hm2u, hu2d, hu2cp⟩
    have hm3Undo : ∃ u3, m3.undo = some u3 ∧ u3.dense = 1#usize ∧ u3.checkpoints.val = [] := by
      obtain ⟨k, conv, eq⟩ := convert w64 1#u64
      obtain ⟨l, hl, val⟩ := len_exact hwf2.1
      have hkl : k = l := UScalar.eq_of_val_eq (by rw [eq, val, hL2Eq]; rfl)
      have hneMax : (l != core.num.Usize.MAX) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro he
        have hv : l.val = (core.num.Usize.MAX).val := congrArg UScalar.val he
        have hmv : (core.num.Usize.MAX).val = Usize.max := rfl
        omega
      unfold parse.IndexMap.insert at happ
      rcases bind_eq_ok happ with ⟨s3, hs3, happ⟩
      simp only [conv, Std.bind_ok, hl, hkl, lt_self_iff_false, ↓reduceIte, hneMax, hm2u] at hs3
      rcases bind_eq_ok hs3 with ⟨⟨old, hm⟩, _, hs3⟩
      cases old with
      | some _ =>
        simp only [core.option.Option.is_some] at hs3
        rcases bind_eq_ok hs3 with ⟨vs, _, hs3⟩
        rcases bind_eq_ok hs3 with ⟨r, hpf, hs3⟩
        cases Result.ok_injective hs3
        cases Result.ok_injective happ
        have hrUndo : m3.undo = some { u2 with sparse := vs } := by
          unfold parse.IndexMap.push_fresh at hpf
          rcases bind_eq_ok hpf with ⟨_, _, hpf⟩
          split at hpf
          · rcases bind_eq_ok hpf with ⟨_, _, hpf⟩
            split at hpf
            · rcases bind_eq_ok hpf with ⟨_, _, hpf⟩; cases Result.ok_injective hpf; rfl
            · rcases bind_eq_ok hpf with ⟨_, _, hpf⟩; cases Result.ok_injective hpf; rfl
          · rcases bind_eq_ok hpf with ⟨_, _, hpf⟩; cases Result.ok_injective hpf; rfl
        exact ⟨_, hrUndo, hu2d, hu2cp⟩
      | none =>
        simp only [core.option.Option.is_some] at hs3
        rcases bind_eq_ok hs3 with ⟨r, hpf, hs3⟩
        cases Result.ok_injective hs3
        cases Result.ok_injective happ
        have hrUndo : m3.undo = some u2 := by
          unfold parse.IndexMap.push_fresh at hpf
          rcases bind_eq_ok hpf with ⟨_, _, hpf⟩
          split at hpf
          · rcases bind_eq_ok hpf with ⟨_, _, hpf⟩
            split at hpf
            · rcases bind_eq_ok hpf with ⟨_, _, hpf⟩; cases Result.ok_injective hpf; rfl
            · rcases bind_eq_ok hpf with ⟨_, _, hpf⟩; cases Result.ok_injective hpf; rfl
          · rcases bind_eq_ok hpf with ⟨_, _, hpf⟩; cases Result.ok_injective hpf; rfl
        exact ⟨_, hrUndo, hu2d, hu2cp⟩
    rcases hm3Undo with ⟨u3, hm3u, hu3d, hu3cp⟩
    have hm4Undo : ∃ u4, m4.undo = some u4 ∧ u4.dense = 2#usize ∧
        ∃ r0 s0, u4.checkpoints.val = [(1#usize, r0, s0)] := by
      unfold parse.IndexMap.begin at hbeg2
      rcases bind_eq_ok hbeg2 with ⟨len3, hlen3, hbeg2⟩
      have hlen3Eq : len3 = 2#usize := UScalar.eq_of_val_eq ((len_value hwf3.1 hlen3).trans hL3Eq)
      rw [hm3u] at hbeg2
      rcases bind_eq_ok hbeg2 with ⟨v4, hv4, hbeg2⟩
      cases Result.ok_injective hbeg2
      exact ⟨_, rfl, hlen3Eq, _, _, by rw [vec_push_val hv4, hu3cp, hu3d]; rfl⟩
    rcases hm4Undo with ⟨u4, hm4u, hu4d, r0, s0, hu4cp⟩
    have hL4Eq : L m4 = 2 := by
      unfold parse.IndexMap.begin at hbeg2
      rcases bind_eq_ok hbeg2 with ⟨_, _, hbeg2⟩
      rw [hm3u] at hbeg2
      rcases bind_eq_ok hbeg2 with ⟨_, _, hbeg2⟩
      cases Result.ok_injective hbeg2; exact hL3Eq
    have hm5Undo : ∃ u5, m5.undo = some u5 ∧ u5.checkpoints.val = [(1#usize, r0, s0)] ∧
        ∃ old, (1#usize, old) ∈ u5.replacements.val := by
      obtain ⟨k, conv, eq⟩ := convert w64 1#u64
      obtain ⟨l, hl, val⟩ := len_exact hwf4.1
      have hk1 : k = 1#usize := UScalar.eq_of_val_eq (by rw [eq]; rfl)
      have hlt : k < l := by change k.val < l.val; rw [hk1, val, hL4Eq]; decide
      unfold parse.IndexMap.insert at hrep
      rcases bind_eq_ok hrep with ⟨s5, hs5, hrep⟩
      simp only [conv, Std.bind_ok, hl, ite_eq_left hlt] at hs5
      rcases bind_eq_ok hs5 with ⟨s1, hs1, hs5⟩
      cases s1 with
      | inr a =>
        split at hs1
        · simp only [lift, Std.bind_ok] at hs1
          have hcast2 : UScalar.cast .Usize 2#u32 = 2#usize := by
            apply UScalar.eq_of_val_eq
            rw [UScalar.cast_val_eq, show UScalarTy.Usize.numBits = 64 by simp [UScalarTy.numBits, w64]]
            decide
          have hne21 : ¬ (UScalar.cast .Usize 2#u32 = k) := by
            rw [hcast2, hk1]; intro h; have := congrArg UScalar.val h; simp at this
          simp only [hne21, ↓reduceIte] at hs1
          rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩; cases Result.ok_injective hs1
        · cases Result.ok_injective hs1
      | inl a =>
        have haUndo : a.undo = some u4 := by
          split at hs1
          · simp only [lift, Std.bind_ok] at hs1
            split at hs1
            · cases Result.ok_injective hs1
            · rcases bind_eq_ok hs1 with ⟨a', hmat, hs1⟩
              cases Sum.inl.inj (Result.ok_injective hs1)
              rw [(materialize hwf4.1 hmat).2.2.2.2, hm4u]
          · cases Sum.inl.inj (Result.ok_injective hs1); exact hm4u
        simp only [lift, Std.bind_ok, haUndo] at hs5
        have hltD : k < u4.dense := by change k.val < u4.dense.val; rw [hk1, hu4d]; decide
        rw [ite_eq_left hltD] at hs5
        rcases bind_eq_ok hs5 with ⟨oldVal, _, hs5⟩
        rcases bind_eq_ok hs5 with ⟨vr, hpush, hs5⟩
        rcases bind_eq_ok hs5 with ⟨⟨_, _⟩, _, hs5⟩
        cases Result.ok_injective hs5
        cases Result.ok_injective hrep
        exact ⟨_, rfl, hu4cp, oldVal, by rw [vec_push_val hpush, hk1]; simp⟩
    rcases hm5Undo with ⟨u5, hm5u, hu5cp, oldVal, hmem5⟩
    unfold parse.IndexMap.commit at hcom
    rw [hm5u] at hcom
    rcases bind_eq_ok hcom with ⟨⟨_, _⟩, hasm6, hcom⟩
    simp only [core.option.Option.as_mut] at hasm6
    rcases Prod.mk.inj (Result.ok_injective hasm6) with ⟨rfl, rfl⟩
    rcases bind_eq_ok hcom with ⟨⟨_, _⟩, hexp6, hcom⟩
    simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp6
    rcases Prod.mk.inj (Result.ok_injective hexp6) with ⟨rfl, rfl⟩
    rcases bind_eq_ok hcom with ⟨⟨cp6, v6⟩, hpop6, hcom⟩
    have hpop6Eq : cp6 = some (1#usize, r0, s0) := by
      have h1 := (vec_pop_getLast hpop6).1
      rw [hu5cp] at h1
      exact h1
    subst hpop6Eq
    cases Result.ok_injective hcom
    exact ⟨{ u5 with dense := 1#usize, checkpoints := v6 }, rfl, rfl, (1#usize, oldVal), hmem5,
      by change ¬ (1#usize).val < (1#usize).val; omega⟩
  exact ⟨hwitness, hwf6, fun {m7} hrb =>
    nested_undo_wf_rollback w64 (snaps := []) hwf6 hrb⟩

end LeapRefinement.Reader.IndexRollback
