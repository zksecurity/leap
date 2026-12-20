module

public import LeapRefinement.Reader.IndexBounds

/-! # Fresh keys at the dense boundary -/

@[expose] public section

namespace LeapRefinement.Reader.IndexBounds

open Aeneas Aeneas.Std Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Models

variable {m : parse.IndexMap} {n : Std.U64}

theorem convert (w64 : System.Platform.numBits = 64) (n : Std.U64) :
    ∃ k : Std.Usize, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from n = .ok (.Ok k) ∧
      k.val = n.val := by
  have hn := n.hBounds
  rw [UScalarTy.U64_numBits_eq] at hn
  have bits : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits, w64]
  have ok : n.val ≤ UScalar.max .Usize := by rw [UScalar.max, bits]; omega
  refine ⟨UScalar.cast .Usize n, ?_, ?_⟩
  · rw [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar,
      ite_eq_left ok]
  · rw [UScalar.cast_val_eq, bits, Nat.mod_eq_of_lt hn]

/-- The extracted identity branch agrees with the exact logical slot. -/
theorem get_identity (w64 : System.Platform.numBits = 64) (b : Bounded m)
    (lt : n.val < m.identity.val) :
    ∃ x, m.get (.Small n) = .ok (some x) ∧ slot m n.val = some x ∧ x.val = n.val := by
  obtain ⟨k, conv, eq⟩ := convert w64 n
  have inside : k < m.identity := eq.trans_lt lt
  obtain ⟨x, hit, val⟩ := slot_identity b lt
  have cast : UScalar.cast .U32 k = x := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, val, eq, Nat.mod_eq_of_lt (lt.trans_le b.1)]
  refine ⟨x, ?_, hit, val⟩
  simp only [parse.IndexMap.get, conv, Std.bind_ok, ite_eq_left inside, lift, cast]

theorem clear_of_empty (e : m.sparse.contents.entries = []) : ClearNext m := by
  intro k v h
  rw [e] at h
  contradiction

theorem clear_iff_lookup (b : Bounded m) :
    ClearNext m ↔ ∀ k : Std.U64, k.val = L m → m.sparse.contents.lookup (.Small k) = none := by
  constructor
  · intro clear k key
    unfold FiniteMap.lookup
    suffices no : m.sparse.contents.entries.find? (fun p =>
        @decide (p.1 = .Small k) (Classical.propDecidable _)) = none by rw [no]; rfl
    apply List.find?_eq_none.mpr
    rintro ⟨i, v⟩ mem eq
    have e : i = .Small k := by simpa using eq
    subst i
    exact (Nat.ne_of_lt (clear k v mem)) key.symm
  · intro miss k v mem
    refine (b.2.2 k v mem).lt_of_ne fun eq => ?_
    have no := miss k eq.symm
    unfold FiniteMap.lookup at no
    have found : (m.sparse.contents.entries.find? (fun p =>
        @decide (p.1 = .Small k) (Classical.propDecidable _))).isSome :=
      List.find?_isSome.mpr ⟨(_, v), mem, by simp⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp found
    rw [hp] at no
    contradiction

private theorem offset (b : Bounded m) {k : Std.Usize} (eq : k.val = L m) :
    (Std.Usize.wrapping_sub k m.identity).val = m.dense.val.length := by
  have lim : L m < UScalar.size .Usize := by
    rw [UScalar.size]
    exact usize_lt_pow_of_le_max b.2.1
  unfold L at lim eq
  rw [Std.Usize.wrapping_sub, UScalar.wrapping_sub_val_eq, eq,
    Nat.add_comm m.identity.val, Nat.add_assoc, Nat.add_sub_of_le (by omega),
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- At the dense boundary the only possible binding is a sparse one. -/
theorem get_at_length (w64 : System.Platform.numBits = 64) (b : Bounded m)
    (key : n.val = L m) : m.get (.Small n) = .ok (m.sparse.contents.lookup (.Small n)) := by
  obtain ⟨k, conv, eq⟩ := convert w64 n
  have atEnd := eq.trans key
  have ge : ¬ k < m.identity := by
    change ¬ k.val < m.identity.val
    rw [atEnd, L]
    omega
  have deref : m.dense.deref.val = m.dense.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  simp only [parse.IndexMap.get, conv, Std.bind_ok, ite_eq_right ge, lift, slice_get_usize_spec,
    deref, offset b atEnd, List.getElem?_eq_none (Nat.le_refl m.dense.val.length)]
  have lookup := hashMap_get_spec _ ingest.Index.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher eqSpec_ingest_index m.sparse (.Small n)
  have borrow : core.borrow.Borrow.Blanket ingest.Index =
      (⟨fun i => Result.ok i⟩ : core.borrow.Borrow ingest.Index ingest.Index) := rfl
  rw [borrow, lookup, Std.bind_ok]
  rfl

theorem get_absent (w64 : System.Platform.numBits = 64) (b : Bounded m)
    (clear : ClearNext m) (key : n.val = L m) : m.get (.Small n) = .ok none := by
  rw [get_at_length w64 b key, (clear_iff_lookup b).mp clear n key]

theorem fresh_absent (w64 : System.Platform.numBits = 64) (b : Bounded m)
    (hit : m.fresh n = .ok (some ())) :
    m.sparse.contents.entries = [] ∧ n.val = L m ∧ m.get (.Small n) = .ok none := by
  obtain ⟨k, conv, eq⟩ := convert w64 n
  obtain ⟨len, hl, val⟩ := len_exact b
  simp only [parse.IndexMap.fresh, hashMap_is_empty_spec, Std.bind_ok] at hit
  split at hit
  · rename_i e
    have nil := List.isEmpty_iff.mp e
    simp only [conv, core.result.Result.ok, Std.bind_ok, hl, core.bool.Bool.then_some,
      decide_eq_true_eq] at hit
    split at hit
    · rename_i h
      have key := eq.symm.trans ((congrArg UScalar.val h).trans val)
      exact ⟨nil, key, get_absent w64 b (clear_of_empty nil) key⟩
    · cases Result.ok_injective hit
  · cases Result.ok_injective hit

end LeapRefinement.Reader.IndexBounds
