module

public import LeapRefinement.Terms.Subst

/-!
# Node Equality, Acyclicity (`children_before`), and Metadata Shape Soundness

Pin-independent and `EndStatement`-independent proofs for:
- `expr_ast.universe_args.UniverseArgs.same` (exact equality on canonical non-empty `UniverseArgs`,
  and exact list equality of `UniverseArgs.toList` whenever returning `true`).
- `verified_node_eq.same` (exact structural node equality on `expr_ast.Node`: returns `true` iff
  the two nodes have the exact same constructor and equal fields, including literal payloads).
- `verified_node_eq.children_before` (topological acyclicity: every child expression handle is
  strictly less than `length`).
- `verified_metadata.shape` (exact correspondence with `ScopeStoreContract.shape_spec`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Error
open Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Leap.Refinement.Terms

/-! ### `UniverseArgs.same` soundness -/

theorem universeArgs_same_loop_spec
    (b a : alloc.sync.Arc (alloc.vec.Vec U32)) (hlen : a.val.length = b.val.length) :
    ∀ (i : Usize) (s : Unit ⊕ Unit),
      i.val ≤ a.val.length →
      expr_ast.universe_args.UniverseArgs.same_loop b a i = ok s →
      (s = Sum.inr () ↔ ∀ k (hk : k < a.val.length), i.val ≤ k → a.val[k]'hk = b.val[k]'(by omega)) := by
  partial_induct expr_ast.universe_args.UniverseArgs.same_loop
  intro f ih i s hle hcall
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at hcall
  by_cases hlt : i < alloc.vec.Vec.len a
  · have hltNat : i.val < a.val.length := hlt
    simp only [hlt, ↓reduceIte] at hcall
    obtain ⟨x, hx, h1⟩ := bind_eq_ok hcall
    obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
    have hxEq : x = a.val[i.val]'hltNat := by
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
        List.getElem?_eq_getElem hltNat] at hx
      exact hx.symm
    have hyEq : y = b.val[i.val]'(by omega) := by
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
        List.getElem?_eq_getElem (by omega : i.val < b.val.length)] at hy
      exact hy.symm
    subst hxEq; subst hyEq
    by_cases hne : (a.val[i.val]'hltNat) != (b.val[i.val]'(by omega))
    · simp only [hne, ↓reduceIte] at h2
      cases Result.ok_injective h2
      constructor
      · intro hc; cases hc
      · intro hall
        have heq := hall i.val hltNat (Nat.le_refl _)
        simp [heq] at hne
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h2
      have heqAt : a.val[i.val]'hltNat = b.val[i.val]'(by omega) :=
        UScalar.eq_of_val_eq (by simpa using hne)
      have hi'Val := Models.usize_wrapping_succ_val i hltNat (alloc.vec.Vec.len_ineq a)
      have hih := ih _ s (by omega) h2
      rw [hih]
      constructor
      · intro hall k hk hge
        by_cases hki : k = i.val
        · subst hki; exact heqAt
        · exact hall k hk (by omega)
      · intro hall k hk hge
        exact hall k hk (by omega)
  · have hge : a.val.length ≤ i.val := by
      have : ¬ i.val < a.val.length := hlt
      omega
    simp only [hlt, ↓reduceIte] at hcall
    cases Result.ok_injective hcall
    exact ⟨fun _ k hk hkge => by omega, fun _ => rfl⟩

theorem universeArgs_same_true {a b : expr_ast.universe_args.UniverseArgs}
    (h : expr_ast.universe_args.UniverseArgs.same a b = ok true) :
    UniverseArgs.toList a = UniverseArgs.toList b := by
  unfold expr_ast.universe_args.UniverseArgs.same at h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some _ => cases Result.ok_injective h
  | some va =>
    cases b with
    | none => cases Result.ok_injective h
    | some vb =>
      simp only [alloc.sync.Arc.deref, lift, bind_ok] at h
      by_cases hne : alloc.vec.Vec.len va != alloc.vec.Vec.len vb
      · simp only [hne, ↓reduceIte] at h; cases Result.ok_injective h
      · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        have hlen : va.val.length = vb.val.length := by
          have h1 : (alloc.vec.Vec.len va).val = (alloc.vec.Vec.len vb).val := by
            have hnot : ¬ (alloc.vec.Vec.len va != alloc.vec.Vec.len vb) = true := hne
            simpa using hnot
          exact h1
        obtain ⟨s, hs, hret⟩ := bind_eq_ok h
        cases s with
        | inl _ => cases Result.ok_injective hret
        | inr u =>
          cases u
          have hall := (universeArgs_same_loop_spec vb va hlen 0#usize (Sum.inr ()) (Nat.zero_le _) hs).mp rfl
          simp only [UniverseArgs.toList]
          exact List.ext_getElem hlen fun k hk1 hk2 => hall k hk1 (Nat.zero_le _)

/-! ### `verified_node_eq.same` soundness -/

/-- Exact structural equality relation on two `expr_ast.Node` values (observing `UniverseArgs`
via `UniverseArgs.toList`, `BigUint` via `.val`, and `String` via exact equality). -/
def NodeSame : expr_ast.Node → expr_ast.Node → Prop
  | .Bound a, .Bound b => a = b
  | .Free a, .Free b => a = b
  | .«Sort» a, .«Sort» b => a = b
  | .Const a x, .Const b y => a = b ∧ UniverseArgs.toList x = UniverseArgs.toList y
  | .App a b, .App c d => a = c ∧ b = d
  | .Lam a b, .Lam c d => a = c ∧ b = d
  | .Pi a b, .Pi c d => a = c ∧ b = d
  | .Let a v b, .Let c w d => a = c ∧ v = w ∧ b = d
  | .Proj n i a, .Proj m j b => n = m ∧ i = j ∧ a = b
  | .Nat a, .Nat b => a.val = b.val
  | .Str a, .Str b => a = b
  | .ByteArray a, .ByteArray b => a = b
  | _, _ => False

private theorem byteArray_toList_loop_eq (b : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]
  by_cases hi : i < b.size
  · simp only [hi, ↓reduceIte]
    have ih := byteArray_toList_loop_eq b (i + 1) (b.get! i :: acc)
    rw [ih]
    have hlt : i < b.data.toList.length := by rw [Array.length_toList]; exact hi
    have hget : b.get! i = b.data.toList[i] := by
      change b.data[i]! = b.data.toList[i]
      rw [getElem!_pos b.data i hi, Array.getElem_toList]
    rw [hget, List.reverse_cons, List.append_assoc, List.singleton_append,
      ← List.cons_getElem_drop_succ (h := hlt)]
  · simp only [hi, ↓reduceIte]
    have hge : b.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_lt hi
    simp only [List.drop_eq_nil_of_le hge, List.append_nil]
termination_by b.size - i

theorem byteArray_toList_eq_data_toList (b : ByteArray) :
    b.toList = b.data.toList := by
  simpa [ByteArray.toList] using byteArray_toList_loop_eq b 0 []

private theorem byte_vec_same_true {a b : alloc.vec.Vec U8}
    (h : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.slice b.slice = ok true) :
    a = b := by
  have he := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a.slice b.slice
    (by intro x y; simp [core.cmp.impls.PartialEqU8.ne])
  rw [h, WP.spec_ok] at he
  exact alloc.vec.Vec.ext a b (congrArg Slice.val (he.mp rfl))

theorem verified_node_eq_same_true {a b : expr_ast.Node}
    (h : verified_node_eq.same a b = ok true) :
    NodeSame a b := by
  unfold verified_node_eq.same at h
  cases a <;> cases b <;>
    simp only [lift, bind_ok, alloc.sync.Arc.deref, core.cmp.impls.PartialEqU32.eq,
      num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq,
      Str.Insts.CoreCmpPartialEqStr.eq, NodeSame] at h ⊢
  all_goals
    try exact absurd (Result.ok_injective h) Bool.false_ne_true
  · simpa using Result.ok_injective h
  · simpa using Result.ok_injective h
  · simpa using Result.ok_injective h
  · rename_i a1 x b1 y
    by_cases heq : a1 = b1
    · simp only [heq, decide_true, ↓reduceIte, Aeneas.Std.bind_assoc, bind_ok] at h
      obtain ⟨eqB, heqB, hret⟩ := bind_eq_ok h
      cases Result.ok_injective hret
      exact ⟨heq, universeArgs_same_true heqB⟩
    · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      cases Result.ok_injective h
  · rename_i a1 b1 c d
    change (if decide (a1 = c) = true then ok (decide (b1 = d)) else ok false) = ok true at h
    by_cases h1 : a1 = c
    · simp only [h1, decide_true, ↓reduceIte] at h
      exact ⟨h1, by simpa using Result.ok_injective h⟩
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at h; cases Result.ok_injective h
  · rename_i a1 b1 c d
    change (if decide (a1 = c) = true then ok (decide (b1 = d)) else ok false) = ok true at h
    by_cases h1 : a1 = c
    · simp only [h1, decide_true, ↓reduceIte] at h
      exact ⟨h1, by simpa using Result.ok_injective h⟩
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at h; cases Result.ok_injective h
  · rename_i a1 b1 c d
    change (if decide (a1 = c) = true then ok (decide (b1 = d)) else ok false) = ok true at h
    by_cases h1 : a1 = c
    · simp only [h1, decide_true, ↓reduceIte] at h
      exact ⟨h1, by simpa using Result.ok_injective h⟩
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at h; cases Result.ok_injective h
  · rename_i a1 v b1 c w d
    by_cases h1 : a1 = c
    · simp only [h1, decide_true, ↓reduceIte] at h
      by_cases h2 : v = w
      · simp only [h2, decide_true, ↓reduceIte, bind_ok] at h
        exact ⟨h1, h2, by simpa using Result.ok_injective h⟩
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok] at h; cases Result.ok_injective h
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok] at h; cases Result.ok_injective h
  · rename_i n i a1 m j b1
    by_cases h1 : n = m
    · simp only [h1, decide_true, ↓reduceIte] at h
      by_cases h2 : i = j
      · simp only [h2, decide_true, ↓reduceIte, bind_ok] at h
        exact ⟨h1, h2, by simpa using Result.ok_injective h⟩
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok] at h; cases Result.ok_injective h
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok] at h; cases Result.ok_injective h
  · simpa using Result.ok_injective h
  · rename_i sa sb
    simp only [alloc.string.String.as_str, Aeneas.Std.bind_assoc, bind_ok] at h
    obtain ⟨xa, hxa, h1⟩ := bind_eq_ok h
    obtain ⟨xb, hxb, h2⟩ := bind_eq_ok h1
    have hstrEq : xa = xb := by simpa [Str.Insts.CoreCmpPartialEqStr.eq] using Result.ok_injective h2
    subst hstrEq
    unfold StdModel.strOfString at hxa hxb
    dsimp only at hxa hxb
    split at hxa
    · split at hxb
      · have hvalEq : sa.toByteArray.toList.map (fun b => U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega)) =
            sb.toByteArray.toList.map (fun b => U8.ofNatCore b.toNat (by have := b.toNat_lt; simp only [UScalarTy.U8_numBits_eq]; omega)) := by
          have := congrArg Slice.val ((Result.ok_injective hxa).trans (Result.ok_injective hxb).symm)
          simpa only [Slice.from_val] using this
        have hlist : sa.toByteArray.toList = sb.toByteArray.toList := by
          refine List.map_injective_iff.mpr ?_ hvalEq
          intro b1 b2 h
          have hNat : b1.toNat = b2.toNat := congrArg UScalar.val h
          rw [← @UInt8.ofNat_toNat b1, ← @UInt8.ofNat_toNat b2, hNat]
        have hba : sa.toByteArray = sb.toByteArray := by
          have hda := byteArray_toList_eq_data_toList sa.toByteArray
          have hdb := byteArray_toList_eq_data_toList sb.toByteArray
          exact ByteArray.ext (Array.ext' (hda.symm.trans (hlist.trans hdb)))
        exact String.toByteArray_inj.mp hba
      · simp at hxb
    · simp at hxa
  · rename_i a b
    simp only [alloc.vec.Vec.as_slice, Aeneas.Std.bind_assoc, bind_ok] at h
    obtain ⟨eqB, heqB, hret⟩ := bind_eq_ok h
    cases Result.ok_injective hret
    exact byte_vec_same_true heqB

/-! ### `verified_node_eq.children_before` topological acyclicity -/

/-- Every child expression handle referenced by `node` is strictly less than `bound`. -/
def NodeChildrenBefore (node : expr_ast.Node) (bound : Nat) : Prop :=
  match node with
  | .App a b | .Lam a b | .Pi a b => a.val < bound ∧ b.val < bound
  | .Let a v b => a.val < bound ∧ v.val < bound ∧ b.val < bound
  | .Proj _ _ a => a.val < bound
  | _ => True

theorem children_before_spec {node : expr_ast.Node} {length : Usize}
    (h : verified_node_eq.children_before node length = ok true) :
    NodeChildrenBefore node length.val := by
  unfold verified_node_eq.children_before at h
  cases node <;>
    simp only [lift, bind_ok, NodeChildrenBefore] at h ⊢
  · rename_i a b
    change (if UScalar.cast .Usize a < length then ok (decide (UScalar.cast .Usize b < length)) else ok false) = ok true at h
    by_cases h1 : UScalar.cast .Usize a < length
    · simp only [h1, ↓reduceIte] at h
      have h2 : UScalar.cast .Usize b < length := by simpa using Result.ok_injective h
      exact ⟨by simpa [U32.cast_Usize_val_eq] using h1, by simpa [U32.cast_Usize_val_eq] using h2⟩
    · simp only [h1, ↓reduceIte] at h; cases Result.ok_injective h
  · rename_i a b
    change (if UScalar.cast .Usize a < length then ok (decide (UScalar.cast .Usize b < length)) else ok false) = ok true at h
    by_cases h1 : UScalar.cast .Usize a < length
    · simp only [h1, ↓reduceIte] at h
      have h2 : UScalar.cast .Usize b < length := by simpa using Result.ok_injective h
      exact ⟨by simpa [U32.cast_Usize_val_eq] using h1, by simpa [U32.cast_Usize_val_eq] using h2⟩
    · simp only [h1, ↓reduceIte] at h; cases Result.ok_injective h
  · rename_i a b
    change (if UScalar.cast .Usize a < length then ok (decide (UScalar.cast .Usize b < length)) else ok false) = ok true at h
    by_cases h1 : UScalar.cast .Usize a < length
    · simp only [h1, ↓reduceIte] at h
      have h2 : UScalar.cast .Usize b < length := by simpa using Result.ok_injective h
      exact ⟨by simpa [U32.cast_Usize_val_eq] using h1, by simpa [U32.cast_Usize_val_eq] using h2⟩
    · simp only [h1, ↓reduceIte] at h; cases Result.ok_injective h
  · rename_i a v b
    by_cases h1 : UScalar.cast .Usize a < length
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : UScalar.cast .Usize v < length
      · simp only [h2, ↓reduceIte, bind_ok] at h
        have h3 : UScalar.cast .Usize b < length := by simpa using Result.ok_injective h
        exact ⟨by simpa [U32.cast_Usize_val_eq] using h1,
               by simpa [U32.cast_Usize_val_eq] using h2,
               by simpa [U32.cast_Usize_val_eq] using h3⟩
      · simp only [h2, ↓reduceIte, bind_ok] at h; cases Result.ok_injective h
    · simp only [h1, ↓reduceIte, bind_ok] at h; cases Result.ok_injective h
  · rename_i n i a
    have h1 : UScalar.cast .Usize a < length := by simpa using Result.ok_injective h
    simpa [U32.cast_Usize_val_eq] using h1

/-! ### `verified_metadata.shape` soundness -/

theorem metadata_shape_spec {nodes : Nat → Option expr_ast.Node} {e : U32} {nd : expr_ast.Node}
    {t : RawTerm} {sh : scope_store.Shape}
    (hcell : nodes e.val = some nd)
    (hden : RawTermDenotes nodes e t)
    (hsh : verified_metadata.shape nd e = ok sh) :
    match sh with
    | .Bound i => t = .bound i.val
    | .Rigid _ => t.maxBound = 0
    | .App a b => ∃ ta tb, t = .app ta tb ∧ RawTermDenotes nodes a ta ∧ RawTermDenotes nodes b tb
    | .Bind true a b => ∃ ta tb, t = .lam ta tb ∧ RawTermDenotes nodes a ta ∧ RawTermDenotes nodes b tb
    | .Bind false a b => ∃ ta tb, t = .pi ta tb ∧ RawTermDenotes nodes a ta ∧ RawTermDenotes nodes b tb
    | .Let a v b => ∃ ta tv tb, t = .letE ta tv tb ∧
        RawTermDenotes nodes a ta ∧ RawTermDenotes nodes v tv ∧ RawTermDenotes nodes b tb
    | .Proj n idx a => ∃ ta, t = .proj n idx ta ∧ RawTermDenotes nodes a ta := by
  unfold verified_metadata.shape at hsh
  cases hden with
  | bound hn => rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh; rfl
  | free hn => rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh; rfl
  | sort hn => rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh; rfl
  | const hn => rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh; rfl
  | app hn hf ha =>
    rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh
    exact ⟨_, _, rfl, hf, ha⟩
  | lam hn ht hb =>
    rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh
    exact ⟨_, _, rfl, ht, hb⟩
  | pi hn ht hb =>
    rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh
    exact ⟨_, _, rfl, ht, hb⟩
  | letE hn ht hv hb =>
    rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh
    exact ⟨_, _, _, rfl, ht, hv, hb⟩
  | proj hn hs =>
    rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh
    exact ⟨_, rfl, hs⟩
  | natLit hn => rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh; rfl
  | strLit hn | byteArrayLit hn => rw [hcell] at hn; cases Option.some.inj hn; cases Result.ok_injective hsh; rfl

end Leap.Refinement.Terms
