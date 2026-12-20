module

public import LeapRefinement.Models.Host

/-! # Dense index lengths and sparse separation -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds

open Aeneas Aeneas.Std Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models

/-- Number of consecutive indices represented by the implicit prefix and vector. -/
def L (m : parse.IndexMap) : Nat := m.identity.val + m.dense.val.length

/-- A small sparse key may equal the boundary, even at saturation. -/
def Separated (m : parse.IndexMap) : Prop :=
  ∀ (n : Std.U64) (v : Std.U32), (ingest.Index.Small n, v) ∈ m.sparse.contents.entries → L m ≤ n.val

def Bounded (m : parse.IndexMap) : Prop :=
  m.identity.val ≤ 2 ^ 32 ∧ L m ≤ Usize.max ∧ Separated m

/-- Stronger than separation at the single index a bare push would occupy. -/
def ClearNext (m : parse.IndexMap) : Prop :=
  ∀ (n : Std.U64) (v : Std.U32), (ingest.Index.Small n, v) ∈ m.sparse.contents.entries → L m < n.val

def afterInsert (m : parse.IndexMap) : ingest.Index → Nat
  | .Small n => if n.val = L m ∧ L m < Usize.max then L m + 1 else L m
  | .Big _ => L m

def identityAt (j : Nat) : Std.U32 :=
  U32.ofNatCore (j % 2 ^ 32) (Nat.mod_lt _ (by decide))

/-- The dense lookup used when comparing a prefix before and after materialization. -/
def slot (a : parse.IndexMap) (j : Nat) : Option Std.U32 :=
  if j < a.identity.val then some (identityAt j)
  else a.dense.val[j - a.identity.val]?

def sparseLog (a : parse.IndexMap) : List (ingest.Index × Option Std.U32) :=
  match a.undo with
  | none => []
  | some u => u.sparse.val

variable {m m' : parse.IndexMap}

theorem separated_iff_lookup : Separated m ↔ ∀ (k : Std.U64) (x : Std.U32),
    m.sparse.contents.lookup (.Small k) = some x → L m ≤ k.val := by
  constructor
  · intro h k x hx
    unfold FiniteMap.lookup at hx
    cases hf : m.sparse.contents.entries.find? (fun p =>
      @decide (p.1 = .Small k) (Classical.propDecidable _)) with
    | none => simp [hf] at hx
    | some p =>
      have mem := List.mem_of_find?_eq_some hf
      have hk := find_key _ _ _ hf
      rcases p with ⟨key, value⟩
      change key = _ at hk
      subst key
      exact h k value mem
  · intro h k x hx
    let pred := fun p : ingest.Index × Std.U32 =>
      @decide (p.1 = .Small k) (Classical.propDecidable _)
    have found : (m.sparse.contents.entries.find? pred).isSome :=
      List.find?_isSome.mpr ⟨(_, x), hx, by simp [pred]⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp found
    apply h k p.2
    unfold FiniteMap.lookup
    rw [hp]
    rfl

/-- Identity slots below the bound store the exact index, including the last 32-bit value. -/
theorem slot_identity (b : Bounded m) {j : Nat} (lt : j < m.identity.val) :
    ∃ x, slot m j = some x ∧ x.val = j := by
  rw [slot, ite_eq_left lt]
  refine ⟨_, rfl, ?_⟩
  exact Nat.mod_eq_of_lt (lt.trans_le b.1)

/-- The machine sum represents the mathematical length without wrapping. -/
theorem len_exact (b : Bounded m) : ∃ k : Std.Usize, m.len = .ok k ∧ k.val = L m := by
  refine ⟨_, rfl, ?_⟩
  rw [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.size]
  exact Nat.mod_eq_of_lt (usize_lt_pow_of_le_max b.2.1)

theorem len_value (b : Bounded m) {k : Std.Usize} (h : m.len = .ok k) : k.val = L m := by
  obtain ⟨a, ha, e⟩ := len_exact b
  rw [← Result.ok_injective (ha.symm.trans h)]
  exact e

theorem empty (id : m.identity = 0#usize) (d : m.dense.val = [])
    (sp : m.sparse.contents.entries = []) : Bounded m ∧ L m = 0 := by
  have zero : L m = 0 := by rw [L, id, d]; rfl
  refine ⟨⟨?_, ?_, ?_⟩, zero⟩
  · rw [id]; exact Nat.zero_le _
  · rw [zero]; exact Nat.zero_le _
  · intro k v h; rw [sp] at h; contradiction

theorem default_map (h : parse.IndexMap.Insts.CoreDefaultDefault.default = .ok m) :
    Bounded m ∧ L m = 0 := by
  unfold parse.IndexMap.Insts.CoreDefaultDefault.default at h
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default, Std.bind_ok] at h
  cases Result.ok_injective h
  exact empty rfl rfl rfl

/-- Re-establish the live bounds from the two truncation branches after replay. -/
theorem truncate {saved : Std.Usize} {replayed : alloc.vec.Vec Std.U32}
    (id : m.identity.val ≤ 2 ^ 32) (le : saved.val ≤ L m) (bound : L m ≤ Usize.max)
    (len : replayed.val.length = m.dense.val.length)
    (sp : ∀ (k : Std.U64) (x : Std.U32), m'.sparse.contents.lookup (.Small k) = some x →
      saved.val ≤ k.val)
    (tr : if saved.val ≤ m.identity.val then m'.identity = saved ∧ m'.dense.val = []
      else m'.identity = m.identity ∧ m'.dense.val = replayed.val.take (saved.val - m.identity.val)) :
    L m' = saved.val ∧ m'.identity.val ≤ m.identity.val ∧ Bounded m' := by
  have shape : L m' = saved.val ∧ m'.identity.val ≤ m.identity.val := by
    unfold L at *
    split at tr
    · rw [tr.1, tr.2, List.length_nil, Nat.add_zero]
      exact ⟨rfl, by assumption⟩
    · rw [tr.1, tr.2, List.length_take, len]
      omega
  refine ⟨shape.1, shape.2, shape.2.trans id, shape.1.le.trans (le.trans bound), ?_⟩
  apply separated_iff_lookup.mpr
  rw [shape.1]
  exact sp

end LeapRefinement.Reader.IndexBounds
