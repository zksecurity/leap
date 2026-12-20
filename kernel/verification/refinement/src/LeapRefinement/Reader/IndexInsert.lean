module

public import LeapRefinement.Reader.IndexMaterialize

/-! # Guarded dense growth and sparse writes -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds

open Aeneas Aeneas.Std Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models

variable {m m' : parse.IndexMap} {i : ingest.Index} {n : Std.U64} {v : Std.U32}

private def Writes (m m' : parse.IndexMap) (i : ingest.Index) : Prop :=
  ∃ added, sparseLog m' = sparseLog m ++ added ∧
    ∀ p ∈ added, p.1 = i ∧ ∀ k : Std.U64, p.1 = .Small k → L m ≤ k.val

private theorem unchanged (h : sparseLog m' = sparseLog m) : Writes m m' i :=
  ⟨[], by rw [List.append_nil, h], by simp⟩

private theorem recorded {old : Option Std.U32}
    (h : sparseLog m' = sparseLog m ++ [(i, old)])
    (lower : ∀ k : Std.U64, i = .Small k → L m ≤ k.val) : Writes m m' i := by
  refine ⟨_, h, ?_⟩
  intro p mem
  rw [List.mem_singleton] at mem
  subst p
  exact ⟨rfl, lower⟩

private theorem index_length {a : alloc.vec.Vec Std.U32} {j : Std.Usize}
    {cur : Std.U32} {back : Std.U32 → alloc.vec.Vec Std.U32}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) a j = .ok (cur, back))
    (x : Std.U32) : (back x).val.length = a.val.length := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  simp [alloc.vec.Vec.set]

private theorem replace_frame {a : parse.IndexMap}
    (ok : Bounded a ∧ L a = L m ∧ sparseLog a = sparseLog m)
    (hid : m'.identity = a.identity) (hd : m'.dense.val.length = a.dense.val.length)
    (sp : m'.sparse = a.sparse) (log : sparseLog m' = sparseLog a) :
    Bounded m' ∧ L m' = L m ∧ Writes m m' i := by
  have len : L m' = L a := by rw [L, hid, hd]; rfl
  refine ⟨⟨by rw [hid]; exact ok.1.1, len.le.trans ok.1.2.1, ?_⟩,
    len.trans ok.2.1, unchanged (log.trans ok.2.2)⟩
  intro k x mem
  rw [sp] at mem
  rw [len]
  exact ok.1.2.2 k x mem

private theorem replace (w64 : System.Platform.numBits = 64) (b : Bounded m)
    (lt : n.val < L m) (h : m.insert (.Small n) v = .ok m') :
    Bounded m' ∧ L m' = L m ∧ Writes m m' (.Small n) := by
  obtain ⟨k, conv, eq⟩ := convert w64 n
  obtain ⟨l, hl, val⟩ := len_exact b
  have less : k < l := show k.val < l.val by rw [eq, val]; exact lt
  simp only [parse.IndexMap.insert, conv, Std.bind_ok, hl, ite_eq_left less] at h
  obtain ⟨out, step, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, step⟩ := bind_eq_ok step
  cases s with
  | inr a =>
    split at hs
    · simp only [lift, Std.bind_ok] at hs
      split at hs
      · cases Sum.inr.inj (Result.ok_injective hs)
        cases Result.ok_injective step
        cases Result.ok_injective h
        exact ⟨b, rfl, unchanged rfl⟩
      · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
    · cases Result.ok_injective hs
  | inl a =>
    have ok : Bounded a ∧ L a = L m ∧ sparseLog a = sparseLog m := by
      split at hs
      · simp only [lift, Std.bind_ok] at hs
        split at hs
        · cases Result.ok_injective hs
        · obtain ⟨a', mat, hs⟩ := bind_eq_ok hs
          cases Sum.inl.inj (Result.ok_injective hs)
          obtain ⟨ba, len, _, _, undo⟩ := materialize b mat
          exact ⟨ba, len, by rw [sparseLog, undo]; rfl⟩
      · cases Sum.inl.inj (Result.ok_injective hs)
        exact ⟨b, rfl, rfl⟩
    clear hs
    simp only [lift, Std.bind_ok] at step
    have hs := step
    cases hu : a.undo with
    | none =>
      rw [hu] at hs
      obtain ⟨⟨_, _⟩, idx, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      cases Result.ok_injective h
      exact replace_frame ok rfl (index_length idx v) rfl (by simp [sparseLog, hu])
    | some undo =>
      rw [hu] at hs
      dsimp only at hs
      split at hs
      · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨⟨_, _⟩, idx, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        cases Result.ok_injective h
        exact replace_frame ok rfl (index_length idx v) rfl (by simp [sparseLog, hu])
      · obtain ⟨⟨_, _⟩, idx, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        cases Result.ok_injective h
        exact replace_frame ok rfl (index_length idx v) rfl (by simp [sparseLog, hu])

private theorem append_frame {a : parse.IndexMap} (w64 : System.Platform.numBits = 64)
    (b : Bounded m) (key : n.val = L m) (room : L m < Usize.max)
    (pf : a.push_fresh v = .ok m') (hid : a.identity = m.identity) (hd : a.dense = m.dense)
    (miss : a.sparse.contents.lookup (.Small n) = none)
    (other : ∀ q, q ≠ .Small n → a.sparse.contents.lookup q = m.sparse.contents.lookup q)
    (log : Writes m a (.Small n)) :
    Bounded m' ∧ L m' = L m + 1 ∧ Writes m m' (.Small n) := by
  have len : L a = L m := by rw [L, hid, hd]; rfl
  have ba : Bounded a := by
    refine ⟨by rw [hid]; exact b.1, len.le.trans b.2.1, separated_iff_lookup.mpr ?_⟩
    intro k x h
    by_cases eq : ingest.Index.Small k = .Small n
    · rw [eq, miss] at h; contradiction
    rw [other _ eq] at h
    rw [len]
    exact separated_iff_lookup.mp b.2.2 k x h
  have clear : ClearNext a := by
    apply (clear_iff_lookup ba).mpr
    intro k val
    have e : k = n := UScalar.eq_of_val_eq ((val.trans len).trans key.symm)
    rw [e, miss]
  obtain ⟨bm, growth, _, undo⟩ := push_value w64 ba (by rw [len]; exact room) clear pf
  have logged : sparseLog m' = sparseLog a := by rw [sparseLog, undo]; rfl
  exact ⟨bm, by rw [growth, len], by unfold Writes; rw [logged]; exact log⟩

private theorem append (w64 : System.Platform.numBits = 64) (b : Bounded m)
    (key : n.val = L m) (room : L m < Usize.max) (h : m.insert (.Small n) v = .ok m') :
    Bounded m' ∧ L m' = L m + 1 ∧ Writes m m' (.Small n) := by
  obtain ⟨k, conv, eq⟩ := convert w64 n
  obtain ⟨l, hl, val⟩ := len_exact b
  have same : k = l := UScalar.eq_of_val_eq ((eq.trans key).trans val.symm)
  subst k
  have ne : l ≠ core.num.Usize.MAX := by
    intro e
    rw [e] at val
    exact (Nat.ne_of_lt room) val.symm
  simp only [parse.IndexMap.insert, conv, Std.bind_ok, hl, lt_self_iff_false,
    bne_iff_ne, ite_eq_left ne, ↓reduceIte] at h
  obtain ⟨out, step, h⟩ := bind_eq_ok h
  obtain ⟨⟨old, hm⟩, rem, step⟩ := bind_eq_ok step
  obtain ⟨hm', hrem, miss, other⟩ := hashMap_remove_spec _ ingest.Index.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher eqSpec_ingest_index m.sparse (.Small n)
  have he := Result.ok_injective (rem.symm.trans hrem)
  have e := (Prod.mk.inj he).2
  subst hm'
  cases u : m.undo with
  | none =>
    rw [u] at step
    obtain ⟨r, pf, step⟩ := bind_eq_ok step
    cases Result.ok_injective step
    cases Result.ok_injective h
    exact append_frame w64 b key room pf rfl rfl miss other (unchanged (by simp [sparseLog, u]))
  | some undo =>
    rw [u] at step
    cases old with
    | none =>
      obtain ⟨r, pf, step⟩ := bind_eq_ok step
      cases Result.ok_injective step
      cases Result.ok_injective h
      exact append_frame w64 b key room pf rfl rfl miss other (unchanged (by simp [sparseLog, u]))
    | some x =>
      obtain ⟨_, log, step⟩ := bind_eq_ok step
      obtain ⟨r, pf, step⟩ := bind_eq_ok step
      cases Result.ok_injective step
      cases Result.ok_injective h
      refine append_frame w64 b key room pf rfl rfl miss other ?_
      apply recorded (old := some x)
      · simp [sparseLog, u, vec_push_val log]
      · intro j e
        cases e
        exact key.ge

private theorem sparse_frame (b : Bounded m)
    (lower : ∀ k : Std.U64, i = .Small k → L m ≤ k.val)
    (hid : m'.identity = m.identity) (hd : m'.dense = m.dense)
    (other : ∀ q, q ≠ i → m'.sparse.contents.lookup q = m.sparse.contents.lookup q) :
    Bounded m' ∧ L m' = L m := by
  have len : L m' = L m := by rw [L, hid, hd]; rfl
  refine ⟨⟨by rw [hid]; exact b.1, len.le.trans b.2.1, separated_iff_lookup.mpr ?_⟩, len⟩
  intro k x h
  rw [len]
  by_cases eq : ingest.Index.Small k = i
  · exact lower k eq.symm
  rw [other _ eq] at h
  exact separated_iff_lookup.mp b.2.2 k x h

private theorem sparse (w64 : System.Platform.numBits = 64) (b : Bounded m)
    (route : ∀ k : Std.U64, i = .Small k → L m < k.val ∨ k.val = L m ∧ L m = Usize.max)
    (h : m.insert i v = .ok m') :
    (Bounded m' ∧ L m' = L m) ∧ Writes m m' i ∧ m'.identity = m.identity ∧
      m'.dense = m.dense ∧ m'.sparse.contents.lookup i = some v := by
  have lower : ∀ k : Std.U64, i = .Small k → L m ≤ k.val := by
    intro k e
    rcases route k e with lt | ⟨eq, _⟩
    · exact lt.le
    · exact eq.ge
  unfold parse.IndexMap.insert at h
  obtain ⟨s, step, h⟩ := bind_eq_ok h
  have path : s = .inl i := by
    cases i with
    | Big _ => exact (Result.ok_injective step).symm
    | Small j =>
      obtain ⟨k, conv, eq⟩ := convert w64 j
      obtain ⟨l, hl, val⟩ := len_exact b
      have le : ¬ k < l := Nat.not_lt_of_ge (val.le.trans ((lower j rfl).trans eq.ge))
      simp only [conv, Std.bind_ok, hl, ite_eq_right le] at step
      rcases route j rfl with lt | ⟨ek, top⟩
      · have ne : k ≠ l := fun e => (Nat.ne_of_lt lt) (val.symm.trans ((congrArg UScalar.val e.symm).trans eq))
        rw [ite_eq_right ne] at step
        exact (Result.ok_injective step).symm
      · have same : k = l := UScalar.eq_of_val_eq ((eq.trans ek).trans val.symm)
        have max : l = core.num.Usize.MAX := UScalar.eq_of_val_eq (val.trans top)
        simp only [same, max, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at step
        exact (Result.ok_injective step).symm
  subst s
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨uk, hk, h⟩ := bind_eq_ok h
  obtain ⟨⟨old, hm⟩, put, h⟩ := bind_eq_ok h
  obtain ⟨_, hit, other⟩ := hashMap_insert_spec _ ingest.Index.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher eqSpec_ingest_index m.sparse hm i v old put
  cases uk with
  | none =>
    cases Result.ok_injective h
    exact ⟨sparse_frame b lower rfl rfl other, unchanged rfl, rfl, rfl, hit⟩
  | some key =>
    have keyEq : key = i := by
      unfold core.option.Option.as_ref at ho
      cases Result.ok_injective ho
      cases u : m.undo with
      | none => rw [u] at hk; cases Result.ok_injective hk
      | some a =>
        rw [u] at hk
        cases i <;> simp [core.option.Option.map,
          parse.IndexMap.insert.closure.Insts.CoreOpsFunctionFnOnceTupleShared0IndexUndoIndex.call_once,
          ingest.Index.Insts.CoreCloneClone.clone, lift] at hk <;> exact hk.symm
    subst key
    cases u : m.undo with
    | none =>
      rw [u] at h
      simp [core.option.Option.as_mut, core.option.Option.unwrapMut0T0] at h
    | some a =>
      rw [u] at h
      simp [core.option.Option.as_mut, core.option.Option.unwrapMut0T0] at h
      obtain ⟨z, log, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      refine ⟨sparse_frame b lower rfl rfl other, ?_, rfl, rfl, hit⟩
      apply recorded (old := old) _ lower
      simp [sparseLog, u, vec_push_val log]

private theorem effect (w64 : System.Platform.numBits = 64) (b : Bounded m)
    (h : m.insert i v = .ok m') : Bounded m' ∧ L m' = afterInsert m i ∧ Writes m m' i := by
  cases i with
  | Big _ =>
    obtain ⟨⟨post, len⟩, log, _⟩ := sparse w64 b (by intro k e; cases e) h
    exact ⟨post, len, log⟩
  | Small k =>
    rcases Nat.lt_trichotomy k.val (L m) with lt | key | gt
    · rw [afterInsert, ite_eq_right (fun p => lt.ne p.1)]
      exact replace w64 b lt h
    · by_cases room : L m < Usize.max
      · rw [afterInsert, ite_eq_left ⟨key, room⟩]
        exact append w64 b key room h
      · have top := Nat.le_antisymm b.2.1 (Nat.le_of_not_gt room)
        obtain ⟨⟨post, len⟩, log, _⟩ := sparse w64 b (by
          intro j e; cases e; exact Or.inr ⟨key, top⟩) h
        rw [afterInsert, ite_eq_right (fun p => room p.2)]
        exact ⟨post, len, log⟩
    · obtain ⟨⟨post, len⟩, log, _⟩ := sparse w64 b (by intro j e; cases e; exact Or.inl gt) h
      rw [afterInsert, ite_eq_right (fun p => gt.ne p.1.symm)]
      exact ⟨post, len, log⟩

/-- Only insertion at the dense boundary with strict room can extend the prefix. -/
theorem insert (w64 : System.Platform.numBits = 64) (b : Bounded m)
    (h : m.insert i v = .ok m') : Bounded m' ∧ L m' = afterInsert m i :=
  ⟨(effect w64 b h).1, (effect w64 b h).2.1⟩

theorem insert_mono (w64 : System.Platform.numBits = 64) (b : Bounded m)
    (h : m.insert i v = .ok m') : Bounded m' ∧ L m ≤ L m' := by
  obtain ⟨ok, len⟩ := insert w64 b h
  refine ⟨ok, ?_⟩
  rw [len]
  cases i with
  | Big _ => exact Nat.le_refl _
  | Small _ => rw [afterInsert]; split <;> omega

/-- Sparse undo entries appended by this insertion refer to the original input key. -/
theorem sparse_writes (w64 : System.Platform.numBits = 64) (b : Bounded m)
    (h : m.insert i v = .ok m') :
    ∃ added, sparseLog m' = sparseLog m ++ added ∧
      ∀ p ∈ added, p.1 = i ∧ ∀ k : Std.U64, p.1 = .Small k → L m ≤ k.val :=
  (effect w64 b h).2.2

theorem saturated (w64 : System.Platform.numBits = 64) (b : Bounded m)
    (top : L m = Usize.max) (key : n.val = L m) (h : m.insert (.Small n) v = .ok m') :
    Bounded m' ∧ L m' = L m ∧ m'.identity = m.identity ∧ m'.dense = m.dense ∧
      m'.sparse.contents.lookup (.Small n) = some v ∧ m'.get (.Small n) = .ok (some v) := by
  obtain ⟨⟨post, len⟩, _, id, d, hit⟩ := sparse w64 b (by
    intro j e; cases e; exact Or.inr ⟨key, top⟩) h
  exact ⟨post, len, id, d, hit, by rw [get_at_length w64 post (key.trans len.symm), hit]⟩

theorem seed (w64 : System.Platform.numBits = 64) (b : Bounded m) (zero : L m = 0)
    (h : m.insert (.Small 0#u64) 0#u32 = .ok m') : Bounded m' ∧ L m' = 1 := by
  obtain ⟨post, len⟩ := insert w64 b h
  exact ⟨post, by simp [len, afterInsert, zero, Usize.max, Usize.numBits, w64]⟩

end LeapRefinement.Reader.IndexBounds
