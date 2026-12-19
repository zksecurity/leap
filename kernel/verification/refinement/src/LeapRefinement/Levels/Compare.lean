module

public import LeapRefinement.Terms.ArenaWF
public import LeapRefinement.Fixpoint
public import LeapRefinement.Terms.Arena
import SessionTheory.ListLemmas
import all Aeneas.Std.Scalar.CheckedOps.Add

/-!
# Universe normalization, polynomial domination, and branch choices

Pin-independent and `EndStatement`-independent proofs for `Kernel.verified_universe` and
`Kernel.verified_level` normalization, polynomial domination, and branch choices over
`Leap.Refinement.Terms.arenaCell`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Leap.Refinement.Terms

open Kernel in
/-- A successful `verified_arena.Arena.get` at `i` reads the arena's cell at `i`. -/
theorem arenaCell_of_get {α : Type} [ArenaRecord α] {a : Kernel.verified_arena.Arena α}
    {i : Usize} {x : α} (h : Kernel.verified_arena.Arena.get ArenaRecord.record a i = ok x) :
    arenaCell a i.val = some x := by
  unfold Kernel.verified_arena.Arena.get at h
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have ho' : arenaCell a i.val = o := arenaCell_of_try_get (by
    unfold Kernel.verified_arena.Arena.try_get
    simpa [alloc.sync.Arc.deref, lift] using ho)
  cases o with
  | none => simp [core.option.Option.expect] at h
  | some v =>
    simp [core.option.Option.expect] at h
    cases h
    exact ho'

end Leap.Refinement.Terms

namespace Leap.Refinement.Levels

/-! ### Monomials, domination, and polynomial comparison -/

abbrev Mono := Option U32 × U32

/-- A monomial comparison valid for every natural assignment of its parameter keys. -/
def Dominates (a b : Mono) : Prop :=
  a.2.val ≤ b.2.val ∧ (a.1 = none ∨ a.1 = b.1)

instance (a b : Mono) : Decidable (Dominates a b) := by unfold Dominates; infer_instance

theorem monomial_le_spec
    (ak : Option U32) (a : U32) (bk : Option U32) (b : U32) :
    Kernel.verified_level.monomial_le ak a bk b = ok (decide (Dominates (ak, a) (bk, b))) := by
  unfold Kernel.verified_level.monomial_le
  by_cases hle : a ≤ b
  · have hleNat : a.val ≤ b.val := by scalar_tac
    simp only [hle, ↓reduceIte]
    cases ak with
    | none =>
      simp [core.option.Option.is_none, Dominates, hleNat]
    | some k =>
      simp only [core.option.Option.is_none, Models.option_eq_u32_spec]
      simp [Dominates, hleNat]
  · simp only [hle, ↓reduceIte]
    have hgt : ¬ (a.val ≤ b.val) := by
      intro hval
      exact hle (by scalar_tac)
    simp [Dominates, hgt]

theorem slice_index_val {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h <;> simp_all

private theorem vec_index_val {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at h
  split at h <;> simp_all

private theorem vec_push_val {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

private theorem drop_of_get {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hi, hx]

/-- A returning dominator search decides whether a sufficient monomial is present in its suffix. -/
theorem has_dominator_spec (key : Option U32) (offset : U32) (rhs : alloc.vec.Vec Mono) :
    ∀ start out, start.val ≤ rhs.val.length →
      Kernel.verified_level.has_dominator key offset rhs start = ok out →
      out = (rhs.val.drop start.val).any (fun b => decide (Dominates (key, offset) b)) := by
  partial_induct Kernel.verified_level.has_dominator
  intro f ih start out hbound h
  dsimp only at h
  split at h
  · next heq =>
    cases Result.ok_injective h
    have heq' : start.val = rhs.val.length := by simpa using congrArg UScalar.val heq
    simp [heq']
  · obtain ⟨⟨other, value⟩, hx, h⟩ := bind_eq_ok h
    have hx' := vec_index_val hx
    simp only [lift, bind_ok] at h
    change (do let b ← Kernel.verified_level.monomial_le key offset other value
               if b then ok true else do
                 f (Usize.wrapping_add start 1#usize)) = ok out at h
    simp only [monomial_le_spec, bind_ok] at h
    rw [drop_of_get hx']
    split at h
    · cases Result.ok_injective h
      simp_all
    · have hlt := (List.getElem?_eq_some_iff.mp hx').1
      have hs := Models.usize_wrapping_succ_val start hlt (alloc.vec.Vec.len_ineq rhs)
      have hnext : (Usize.wrapping_add start 1#usize).val ≤ rhs.val.length := by omega
      have hi := ih _ out hnext h
      simp_all

/-- A returning polynomial comparison decides pointwise domination of every remaining monomial. -/
theorem polynomial_le_spec (lhs rhs : alloc.vec.Vec Mono) :
    ∀ start out, start.val ≤ lhs.val.length →
      Kernel.verified_level.polynomial_le lhs rhs start = ok out →
      out = (lhs.val.drop start.val).all
        (fun a => rhs.val.any (fun b => decide (Dominates a b))) := by
  partial_induct Kernel.verified_level.polynomial_le
  intro f ih start out hbound h
  dsimp only at h
  split at h
  · next heq =>
    cases Result.ok_injective h
    have heq' : start.val = lhs.val.length := by simpa using congrArg UScalar.val heq
    simp [heq']
  · obtain ⟨⟨key, value⟩, hx, h⟩ := bind_eq_ok h
    have hx' := vec_index_val hx
    simp only [lift, bind_ok] at h
    change (do let head ← Kernel.verified_level.has_dominator key value rhs 0#usize
               if head then do
                 f (Usize.wrapping_add start 1#usize)
               else ok false) = ok out at h
    obtain ⟨head, hh, h⟩ := bind_eq_ok h
    have hhead := has_dominator_spec key value rhs 0#usize head (by simp) hh
    simp at hhead
    rw [drop_of_get hx']
    cases head
    · cases Result.ok_injective h
      simp_all
    · have hlt := (List.getElem?_eq_some_iff.mp hx').1
      have hs := Models.usize_wrapping_succ_val start hlt (alloc.vec.Vec.len_ineq lhs)
      have hnext : (Usize.wrapping_add start 1#usize).val ≤ lhs.val.length := by omega
      have hi := ih _ out hnext h
      simp_all

/-- Natural evaluation of a normalized monomial. -/
def monoEval (φ : U32 → Nat) (m : Mono) : Nat :=
  (match m.1 with | none => 0 | some p => φ p) + m.2.val

@[simp] theorem monoEval_zero (m : Mono) : monoEval (fun _ => 0) m = m.2.val := by
  obtain ⟨k, v⟩ := m
  cases k <;> simp [monoEval]

/-- Natural evaluation of a finite maximum of monomials. -/
def polyEval (φ : U32 → Nat) : List Mono → Nat
  | [] => 0
  | m :: ms => max (monoEval φ m) (polyEval φ ms)

theorem Dominates.sound {a b : Mono} (h : Dominates a b) (φ : U32 → Nat) :
    monoEval φ a ≤ monoEval φ b := by
  obtain ⟨hle, he⟩ := h
  rcases he with he | he
  · simp only [monoEval, he]
    cases b.1 <;> simp_all; omega
  · simp only [monoEval, he]
    omega

theorem polyEval_append (φ : U32 → Nat) (xs ys : List Mono) :
    polyEval φ (xs ++ ys) = max (polyEval φ xs) (polyEval φ ys) := by
  induction xs with
  | nil => simp [polyEval]
  | cons x xs ih => simp [polyEval, ih, Nat.max_assoc]

theorem polyEval_member {φ : U32 → Nat} {xs : List Mono} {x : Mono}
    (h : x ∈ xs) : monoEval φ x ≤ polyEval φ xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

theorem polyEval_bound {φ : U32 → Nat} {xs : List Mono} {n : Nat}
    (h : ∀ x ∈ xs, monoEval φ x ≤ n) : polyEval φ xs ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih => exact max_le (h x (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- The generated polynomial comparator is sound at every natural valuation. -/
theorem polynomial_le_sound {lhs rhs : alloc.vec.Vec Mono}
    (h : Kernel.verified_level.polynomial_le lhs rhs 0#usize = ok true) :
    ∀ φ, polyEval φ lhs.val ≤ polyEval φ rhs.val := by
  have hh := polynomial_le_spec lhs rhs 0#usize true (by simp) h
  have hall := hh.symm
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hall
  simp at hall
  intro φ
  have aux : ∀ ms : List Mono,
      (∀ a ∈ ms, ∃ b ∈ rhs.val, Dominates a b) → polyEval φ ms ≤ polyEval φ rhs.val := by
    intro ms
    induction ms with
    | nil => simp [polyEval]
    | cons a ms ih =>
      intro hall
      obtain ⟨b, hb, hab⟩ := hall a (by simp)
      have ha := hab.sound φ |>.trans (polyEval_member hb)
      have ht := ih (fun a ha => hall a (by simp [ha]))
      exact max_le ha ht
  exact aux lhs.val (by simpa [eq_comm] using hall)

private theorem poly_lt {φ : U32 → Nat} {ms : List Mono} {n : Nat}
    (hn : 0 < n) (h : ∀ m ∈ ms, monoEval φ m < n) : polyEval φ ms < n := by
  induction ms with
  | nil => exact hn
  | cons m ms ih => exact max_lt (h m (by simp)) (ih (fun m hm => h m (by simp [hm])))

/-- Failure to dominate one monomial has a natural countervaluation when `rhs ≠ []`. -/
theorem not_dominated_witness (a : Mono) (rhs : List Mono) (hne : rhs ≠ [])
    (h : ∀ b ∈ rhs, ¬ Dominates a b) :
    ∃ φ : U32 → Nat, polyEval φ rhs < monoEval φ a := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have off_bound : ∀ b ∈ first :: rest, b.2.val ≤ polyEval (fun _ => 0) (first :: rest) := by
    intro b hb
    have hh := polyEval_member (φ := fun _ => 0) hb
    simpa only [monoEval_zero] using hh
  cases a with
  | mk key off =>
    cases key with
    | none =>
      refine ⟨fun _ => 0, poly_lt ?_ ?_⟩
      · have hh := h first (by simp)
        simp only [Dominates, true_or, and_true, not_le] at hh
        simpa [monoEval] using Nat.lt_of_le_of_lt (Nat.zero_le _) hh
      · intro b hb
        have hh := h b hb
        simp only [Dominates, true_or, and_true, not_le] at hh
        simpa only [monoEval_zero] using hh
    | some p =>
      let m := polyEval (fun _ => 0) (first :: rest)
      let φ : U32 → Nat := fun q => if q = p then m + 1 else 0
      refine ⟨φ, poly_lt ?_ ?_⟩
      · simp [monoEval, φ]
      · intro b hb
        obtain ⟨key, value⟩ := b
        cases key with
        | none =>
          have hh := off_bound (none, value) hb
          simp only at hh
          simp only [monoEval, φ, ↓reduceIte]
          change 0 + value.val < m + 1 + off.val
          omega
        | some q =>
          by_cases hpq : q = p
          · subst q
            have hh := h (some p, value) hb
            simp only [Dominates, or_true, and_true, not_le] at hh
            simp only [monoEval, φ, ↓reduceIte]
            omega
          · have hh := off_bound (some q, value) hb
            simp only at hh
            simp only [monoEval, φ, ite_eq_right hpq, ↓reduceIte]
            change 0 + value.val < m + 1 + off.val
            omega

/-- For nonempty `rhs`, `verified_level.polynomial_le` is both sound and complete. -/
theorem polynomial_le_complete {lhs rhs : alloc.vec.Vec Mono} {answer : Bool}
    (hne : rhs.val ≠ [])
    (h : Kernel.verified_level.polynomial_le lhs rhs 0#usize = ok answer) :
    answer = true ↔ ∀ φ, polyEval φ lhs.val ≤ polyEval φ rhs.val := by
  constructor
  · intro ha
    subst answer
    exact polynomial_le_sound h
  · intro hsem
    have hs := polynomial_le_spec lhs rhs 0#usize answer (by simp) h
    by_contra ha
    have hnot : ¬ lhs.val.all (fun a => rhs.val.any (fun b => decide (Dominates a b))) = true := by
      intro ht
      exact ha (hs.trans ht)
    have hex : ∃ a ∈ lhs.val, ∀ b ∈ rhs.val, ¬ Dominates a b := by
      simp only [List.all_eq_true, not_forall] at hnot
      obtain ⟨a, hamem, hbad⟩ := hnot
      refine ⟨a, hamem, ?_⟩
      intro b hb hd
      apply hbad
      exact List.any_eq_true.mpr ⟨b, hb, by simpa using hd⟩
    obtain ⟨a, ha, hbad⟩ := hex
    obtain ⟨φ, hφ⟩ := not_dominated_witness a rhs.val hne hbad
    have hmono := polyEval_member (φ := φ) ha
    have hh := hsem φ
    omega

/-! ### Polynomial insert, merge, and increment (`Polynomial.lean`) -/

private theorem option_eq_u32 (a b : Option U32) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32 a b =
      ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqU32.eq]

/-- A successful key search points to a monomial with the requested parameter. -/
theorem find_key_loop_spec (poly : Slice Mono) (key : Option U32) :
    ∀ i j, Kernel.verified_universe.find_key_loop poly key i = ok (some j) →
      ∃ m, poly.val[j.val]? = some m ∧ m.1 = key := by
  partial_induct Kernel.verified_universe.find_key_loop
  intro f ih i j h
  dsimp only at h
  split at h
  · obtain ⟨⟨k, v⟩, hx, h⟩ := bind_eq_ok h
    simp only [option_eq_u32, lift, bind_ok, decide_eq_true_eq] at h
    change (if k = key then ok (some i) else f (Usize.wrapping_add i 1#usize)) = ok (some j) at h
    split at h
    · cases Option.some.inj (Result.ok_injective h)
      exact ⟨_, slice_index_val hx, by simpa using ‹(k, v).1 = key›⟩
    · exact ih _ j h
  · simp at h

private theorem polyEval_set {φ : U32 → Nat} {xs : List Mono} {i : Nat} {old new : Mono}
    (hi : xs[i]? = some old) (hle : monoEval φ old ≤ monoEval φ new) :
    polyEval φ (xs.set i new) = max (polyEval φ xs) (monoEval φ new) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst x
      simp only [List.set_cons_zero, polyEval]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      simp [polyEval, ih hi, Nat.max_left_comm, Nat.max_comm]

/-- Polynomial insertion preserves old monomials or adds the supplied monomial, taking their max. -/
theorem poly_insert_spec {poly : alloc.vec.Vec Mono} {entry : Mono} {out}
    (h : Kernel.verified_universe.insert poly entry = ok (some (), out)) :
    out.val ≠ [] ∧ (∀ m ∈ out.val, m = entry ∨ m ∈ poly.val) ∧
      ∀ φ, polyEval φ out.val = max (polyEval φ poly.val) (monoEval φ entry) := by
  unfold Kernel.verified_universe.insert at h
  obtain ⟨found, hf, h⟩ := bind_eq_ok h
  cases found with
  | none =>
    dsimp +zeta +iota +proj +zetaDelta only at h
    split at h
    · simp at h
    · obtain ⟨out', hp, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rw [vec_push_val hp]
      exact ⟨by simp, by simp [or_comm], by simp [polyEval_append, polyEval]⟩
  | some i =>
    obtain ⟨old, hi, hk⟩ := find_key_loop_spec _ _ _ _ hf
    obtain ⟨⟨k, v⟩, hx, h⟩ := bind_eq_ok h
    have hx' := vec_index_val hx
    have hi : poly.val[i.val]? = some old := by simpa [alloc.vec.Vec.deref] using hi
    have he : old = (k, v) := Option.some.inj (hi.symm.trans hx')
    subst old
    have hk : k = entry.1 := hk
    change (if v < entry.2 then do
      let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Mono) poly i
      ok (some (), back entry)
      else ok (some (), poly)) = ok (some (), out) at h
    split at h
    · simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
      obtain ⟨⟨_, back⟩, hm, h⟩ := bind_eq_ok h
      obtain ⟨x, _, hm⟩ := bind_eq_ok hm
      cases Result.ok_injective hm
      cases Result.ok_injective h
      simp only [alloc.vec.Vec.set_val_eq]
      refine ⟨?_, ?_, ?_⟩
      · have hb := (List.getElem_of_getElem? hi).choose
        intro he
        have := congrArg List.length he
        simp only [List.length_set, List.length_nil] at this
        omega
      · intro m hm
        exact (List.mem_or_eq_of_mem_set hm).symm
      · intro φ
        apply polyEval_set hi
        simp only [monoEval, hk]
        have hv : v.val < entry.2.val := by scalar_tac
        omega
    · cases Result.ok_injective h
      refine ⟨?_, fun _ hm => .inr hm, ?_⟩
      · intro he; simp [he] at hi
      · intro φ
        apply (Nat.max_eq_left ?_).symm
        apply Nat.le_trans _ (polyEval_member (List.mem_of_getElem? hi))
        simp only [monoEval, hk]
        have hv : entry.2.val ≤ v.val := by scalar_tac
        omega

/-- A successful merge computes the maximum of its initial accumulator and the unprocessed suffix. -/
theorem merge_loop_spec (rhs : Slice Mono) :
    ∀ lhs i out, Kernel.verified_universe.merge_loop rhs lhs i = ok (some (), out) →
      (∀ m ∈ out.val, m ∈ lhs.val ∨ m ∈ rhs.val.drop i.val) ∧
      (lhs.val ≠ [] → out.val ≠ []) ∧
      ∀ φ, polyEval φ out.val = max (polyEval φ lhs.val) (polyEval φ (rhs.val.drop i.val)) := by
  partial_induct Kernel.verified_universe.merge_loop
  intro f ih lhs i out h
  dsimp only at h
  split at h
  · obtain ⟨m, hm, h⟩ := bind_eq_ok h
    obtain ⟨⟨o, lhs'⟩, hp, h⟩ := bind_eq_ok h
    cases o with
    | none => simp at h
    | some u =>
      cases u
      simp only [lift, bind_ok] at h
      have hi := ih lhs' _ out h
      have hp' := poly_insert_spec hp
      have hx := slice_index_val hm
      obtain ⟨hb, he⟩ := List.getElem?_eq_some_iff.mp hx
      rw [List.drop_eq_getElem_cons hb, he]
      have hnext := Models.usize_wrapping_succ_val i hb (Slice.length_ineq rhs)
      rw [hnext] at hi
      refine ⟨?_, fun _ => hi.2.1 hp'.1, ?_⟩
      · intro x hx
        rcases hi.1 x hx with hx | hx
        · rcases hp'.2.1 x hx with rfl | hx
          · exact .inr List.mem_cons_self
          · exact .inl hx
        · exact .inr (List.mem_cons_of_mem _ hx)
      · intro φ
        rw [hi.2.2 φ, hp'.2.2 φ]
        simp only [polyEval, Nat.max_assoc]
  · cases Result.ok_injective h
    have hb : rhs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_iff.mpr hb, polyEval]

/-- Successful increment shifts every unprocessed offset by one and preserves parameter keys. -/
theorem increment_loop_spec :
    ∀ poly i out, Kernel.verified_universe.increment_loop poly i = ok (some (), out) →
      out.val.length = poly.val.length ∧
      ∀ j m, poly.val[j]? = some m → ∃ n, out.val[j]? = some n ∧
        n.1 = m.1 ∧ n.2.val = m.2.val + (if i.val ≤ j then 1 else 0) := by
  partial_induct Kernel.verified_universe.increment_loop
  intro f ih poly i out h
  dsimp only at h
  split at h
  · obtain ⟨⟨key, offset⟩, hx, h⟩ := bind_eq_ok h
    simp only [hx, lift, bind_ok] at h
    change (do
      match U32.checked_add offset 1#u32 with
      | some val => do
        let s ← Slice.update poly i (key, val)
        f s (Usize.wrapping_add i 1#usize)
      | none => ok (none, poly)) = ok (some (), out) at h
    cases hc : U32.checked_add offset 1#u32 with
    | none => simp [hc] at h
    | some val =>
      rw [hc] at h
      obtain ⟨s, hu, h⟩ := bind_eq_ok h
      let next := Usize.wrapping_add i 1#usize
      have hx' := slice_index_val hx
      have hu' : s.val = poly.val.set i.val (key, val) := by
        unfold Slice.update at hu
        rw [hx'] at hu
        cases Result.ok_injective hu
        simp
      have hv : val.val = offset.val + 1 := by
        have hs := UScalar.add_equiv offset 1#u32
        have he : offset + 1#u32 = ok val := by
          unfold U32.checked_add core.num.checked_add_UScalar Option.ofResult at hc
          split at hc <;> simp_all
        rw [he] at hs
        exact hs.2.1
      have hnext : next.val = i.val + 1 := Models.usize_wrapping_succ_val i
        (List.getElem?_eq_some_iff.mp hx').1 (Slice.length_ineq poly)
      have hi := ih s next out h
      refine ⟨by simpa [hu'] using hi.1, ?_⟩
      intro j m hm
      by_cases he : i.val = j
      · have hm' : m = (key, offset) := by
          rw [← he] at hm
          exact Option.some.inj (hm.symm.trans hx')
        subst m
        obtain ⟨n, hn, hk, hv'⟩ := hi.2 j (key, val) (by
          rw [hu', ← he]
          exact List.getElem?_set_self (List.getElem_of_getElem? hx').choose)
        refine ⟨n, hn, hk, ?_⟩
        have hlt : ¬ next.val ≤ j := by omega
        have hle : i.val ≤ j := by omega
        simp only [hlt, hle, ↓reduceIte] at hv' ⊢
        omega
      · obtain ⟨n, hn, hk, hv'⟩ := hi.2 j m (by
          rw [hu', List.getElem?_set_ne he]
          exact hm)
        refine ⟨n, hn, hk, ?_⟩
        rw [hnext] at hv'
        have heq : (i.val + 1 ≤ j) ↔ (i.val ≤ j) := by omega
        simpa only [heq] using hv'
  · cases Result.ok_injective h
    have hb : poly.val.length ≤ i.val := by scalar_tac
    refine ⟨rfl, ?_⟩
    intro j m hm
    have hj := (List.getElem_of_getElem? hm).choose
    exact ⟨m, hm, rfl, by simp [show ¬ i.val ≤ j by omega]⟩

private theorem shifted_poly {φ : U32 → Nat} {xs ys : List Mono}
    (h : List.Forall₂ (fun a b : Mono => b.1 = a.1 ∧ b.2.val = a.2.val + 1) xs ys)
    (hne : xs ≠ []) : polyEval φ ys = polyEval φ xs + 1 := by
  induction h with
  | nil => contradiction
  | @cons a b xs ys hab htail ih =>
    have hb : monoEval φ b = monoEval φ a + 1 := by simp [monoEval, hab.1, hab.2, Nat.add_assoc]
    cases xs with
    | nil => cases htail; simp [polyEval, hb]
    | cons x xs =>
      have ht := ih (by simp)
      simp only [polyEval, hb, ht]
      omega

/-- The public increment operation preserves nonemptiness and shifts polynomial evaluation by one. -/
theorem increment_spec {poly out : Slice Mono} (hne : poly.val ≠ [])
    (h : Kernel.verified_universe.increment poly = ok (some (), out)) :
    out.val ≠ [] ∧ (∀ m ∈ out.val, 0 < m.2.val) ∧
      ∀ φ, polyEval φ out.val = polyEval φ poly.val + 1 := by
  have hi := increment_loop_spec poly 0#usize out h
  have hr : List.Forall₂ (fun a b : Mono => b.1 = a.1 ∧ b.2.val = a.2.val + 1)
      poly.val out.val := by
    apply List.forall₂_of_length_eq_of_get hi.1.symm
    intro i h₁ h₂
    obtain ⟨n, hn, hk, hv⟩ := hi.2 i poly.val[i] (List.getElem?_eq_getElem h₁)
    have he : n = out.val[i] := by simpa [List.getElem?_eq_getElem h₂] using hn.symm
    subst n
    exact ⟨hk, by simpa using hv⟩
  refine ⟨?_, ?_, fun φ => shifted_poly hr hne⟩
  · intro he
    have := hr.length_eq
    simp [he] at this
    exact hne this
  · intro m hm
    obtain ⟨a, _, ha⟩ := List.Forall₂.mem_right hr _ hm
    omega

/-! ### Natural handle valuations and branch choices (`Valuation.lean`, `Choices.lean`) -/

/-- Natural evaluation of a universe arena handle under a handle-indexed valuation `ρ : U32 → Nat`. -/
inductive ValueReads (source : Kernel.verified_arena.Arena Kernel.level_ast.Univ)
    (ρ : U32 → Nat) : U32 → Nat → Prop where
  | zero {i} : arenaCell source i.val = some .Zero → ValueReads source ρ i 0
  | param {i p} : arenaCell source i.val = some (.Param p) → ValueReads source ρ i (ρ p)
  | succ {i a n} : arenaCell source i.val = some (.Succ a) →
      ValueReads source ρ a n → ValueReads source ρ i (n + 1)
  | max {i a b n m} : arenaCell source i.val = some (.Max a b) →
      ValueReads source ρ a n → ValueReads source ρ b m → ValueReads source ρ i (max n m)
  | imax {i a b n m} : arenaCell source i.val = some (.IMax a b) →
      ValueReads source ρ a n → ValueReads source ρ b m →
      ValueReads source ρ i (if m = 0 then 0 else max n m)

theorem ValueReads.functional {source ρ i n m}
    (h : ValueReads source ρ i n) (h' : ValueReads source ρ i m) : n = m := by
  induction h generalizing m <;> cases h' <;> simp_all <;> grind

/-- The first zero/positive decision made for a universe parameter. -/
def decision : List (U32 × Bool) → U32 → Option Bool
  | [], _ => none
  | (p, b) :: cs, q => if p = q then some b else decision cs q

/-- Positive branches use a fresh natural variable plus one; zero branches use zero. -/
def assignment (cs : List (U32 × Bool)) (ρ : U32 → Nat) (p : U32) : Nat :=
  match decision cs p with
  | none => ρ p
  | some false => 0
  | some true => ρ p + 1

theorem decision_append (cs ds : List (U32 × Bool)) (p : U32) :
    decision (cs ++ ds) p = (decision cs p).or (decision ds p) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => obtain ⟨q, b⟩ := c; simp [decision, ih]; split <;> simp_all

/-- Every assignment lies in the zero branch or in the successor branch of an undecided parameter. -/
theorem assignment_cases {cs p} (hp : decision cs p = none) (ρ : U32 → Nat) :
    (∃ ψ, assignment (cs ++ [(p, false)]) ψ = assignment cs ρ) ∨
      ∃ ψ, assignment (cs ++ [(p, true)]) ψ = assignment cs ρ := by
  by_cases hz : ρ p = 0
  · left
    refine ⟨ρ, ?_⟩
    funext q
    simp only [assignment, decision_append, decision]
    by_cases hq : p = q
    · subst q; simp [hp, hz]
    · simp [hq, Option.or_none]
  · right
    refine ⟨fun q => if q = p then ρ p - 1 else ρ q, ?_⟩
    funext q
    simp only [assignment, decision_append, decision]
    by_cases hq : p = q
    · subst q; simp [hp]; omega
    · have hqp : q ≠ p := Ne.symm hq
      simp [hq, hqp, Option.or_none]

/-- Generated branch lookup implements first-match choice selection. -/
theorem choice_lookup_spec (cs : Slice (U32 × Bool)) (p : U32) :
    ∀ i out, Kernel.verified_universe.lookup cs p i = ok out →
      out = decision (cs.val.drop i.val) p := by
  partial_induct Kernel.verified_universe.lookup
  intro f ih i out h
  dsimp only at h
  split at h
  · next he =>
    cases Result.ok_injective h
    have he' : i.val = cs.val.length := by simpa using congrArg UScalar.val he
    simp [he', decision]
  · obtain ⟨⟨q, b⟩, hx, h⟩ := bind_eq_ok h
    simp only [hx, lift, bind_ok] at h
    change (if q = p then ok (some b) else f (Usize.wrapping_add i 1#usize)) = ok out at h
    have hx' := slice_index_val hx
    rw [drop_of_get hx', decision]
    split at h
    · cases Result.ok_injective h; simp_all
    · have hs := Models.usize_wrapping_succ_val i
        (List.getElem?_eq_some_iff.mp hx').1 (Slice.length_ineq cs)
      have hi := ih _ out h
      simp [*]

/-- The generated copy loop appends precisely the remaining choice suffix. -/
theorem extend_loop_spec (cs : Slice (U32 × Bool)) :
    ∀ acc i out, Kernel.verified_universe.extend_loop cs acc i = ok out →
      out.val = acc.val ++ cs.val.drop i.val := by
  partial_induct Kernel.verified_universe.extend_loop
  intro f ih acc i out h
  dsimp only at h
  split at h
  · obtain ⟨p, hp, h⟩ := bind_eq_ok h
    obtain ⟨acc', ha, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    have hp' := slice_index_val hp
    have hs := Models.usize_wrapping_succ_val i
      (List.getElem?_eq_some_iff.mp hp').1 (Slice.length_ineq cs)
    rw [ih acc' _ out h, vec_push_val ha, drop_of_get hp', hs]
    simp [List.append_assoc]
  · cases Result.ok_injective h
    have hb : cs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_iff.mpr hb]

/-- A successful branch extension appends exactly one zero/positive decision. -/
theorem extend_spec {cs p bit out}
    (h : Kernel.verified_universe.extend cs p bit = ok (some out)) :
    out.val = cs.val ++ [(p, bit)] := by
  unfold Kernel.verified_universe.extend at h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨acc, ha, h⟩ := bind_eq_ok h
    obtain ⟨out', ho, h⟩ := bind_eq_ok h
    cases Option.some.inj (Result.ok_injective h)
    rw [vec_push_val ho, extend_loop_spec cs _ _ _ ha]
    simp

private def ClassifyPost (xs : List Mono) (v : Option U32) : Sum Unit (Option U32) → Prop
  | .inl _ => ∃ m ∈ xs, 0 < m.2.val
  | .inr w => (∀ m ∈ xs, m.2.val = 0) ∧
      (w = none → v = none ∧ ∀ m ∈ xs, m.1 = none) ∧
      ∀ n, w = some n → v = some n ∨ (some n, 0#u32) ∈ xs

private theorem classify_cons (xs : List Mono) (v key : Option U32) (out : Sum Unit (Option U32))
    (h : ClassifyPost xs (if key.isSome then key else v) out) :
    ClassifyPost ((key, 0#u32) :: xs) v out := by
  cases out with
  | inl u => obtain ⟨m, hm, hp⟩ := h; exact ⟨m, List.mem_cons_of_mem _ hm, hp⟩
  | inr w =>
    cases key <;> simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte, ClassifyPost] at h ⊢
    all_goals simp only [List.mem_cons, forall_eq_or_imp]; grind

private theorem classify_loop_spec (poly : Slice Mono) :
    ∀ v i out, Kernel.verified_universe.classify_loop poly v i = ok out →
      ClassifyPost (poly.val.drop i.val) v out := by
  partial_induct Kernel.verified_universe.classify_loop
  intro f ih v i out h
  dsimp only at h
  split at h
  · obtain ⟨⟨key, offset⟩, hx, h⟩ := bind_eq_ok h
    simp only [hx, lift, bind_ok] at h
    change (if offset > 0#u32 then ok (Sum.inl ()) else do
      let w ← if core.option.Option.is_some key then ok key else ok v
      f w (Usize.wrapping_add i 1#usize)) = ok out at h
    have hx' := slice_index_val hx
    rw [drop_of_get hx']
    split at h
    · cases Result.ok_injective h
      exact ⟨(key, offset), List.mem_cons_self, by scalar_tac⟩
    · have hz : offset = 0#u32 := by scalar_tac
      subst offset
      cases key <;>
        simp only [core.option.Option.is_some, Option.isSome, Bool.false_eq_true, bind_ok,
          ↓reduceIte] at h
      all_goals
        have hs := Models.usize_wrapping_succ_val i
          (List.getElem?_eq_some_iff.mp hx').1 (Slice.length_ineq poly)
        have hi := ih _ _ out h
        rw [hs] at hi
        apply classify_cons
        simpa [Option.isSome] using hi
  · cases Result.ok_injective h
    have hb : poly.val.length ≤ i.val := by scalar_tac
    simp [ClassifyPost, List.drop_eq_nil_iff.mpr hb]

/-- Classification provides universal positivity, universal zero, or an unshifted variable monomial. -/
theorem classify_spec {poly : Slice Mono} {out}
    (h : Kernel.verified_universe.classify poly = ok out) :
    match out with
    | .Positive => ∀ φ, 0 < polyEval φ poly.val
    | .Zero => ∀ φ, polyEval φ poly.val = 0
    | .Variable n => (some n, 0#u32) ∈ poly.val := by
  unfold Kernel.verified_universe.classify at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have hp := classify_loop_spec poly none 0#usize r hr
  change ClassifyPost poly.val none r at hp
  cases r with
  | inl u =>
    cases Result.ok_injective h
    obtain ⟨m, hm, hv⟩ := hp
    intro φ
    have hb := polyEval_member (φ := φ) hm
    have ho : m.2.val ≤ monoEval φ m := by unfold monoEval; omega
    omega
  | inr v =>
    cases v with
    | none =>
      cases Result.ok_injective h
      intro φ
      apply Nat.eq_zero_of_le_zero
      apply polyEval_bound
      intro m hm
      simp [monoEval, (hp.2.1 rfl).2 m hm, hp.1 m hm]
    | some n =>
      cases Result.ok_injective h
      exact (hp.2.2 n rfl).resolve_left (by simp)

/-! ### Normalizer soundness (`Normalization.lean`) -/

/-- Every unshifted variable in a normalized polynomial remains undecided. -/
def PolyChoices (cs : List (U32 × Bool)) (xs : List Mono) : Prop :=
  ∀ p, (some p, 0#u32) ∈ xs → decision cs p = none

/-- Successful normalization preserves all natural readings; a split names an undecided variable. -/
def NormalizePost (source : Kernel.verified_arena.Arena Kernel.level_ast.Univ) (id : U32)
    (cs : List (U32 × Bool)) :
    Option (core.result.Result (alloc.vec.Vec Mono) U32) → Prop
  | none => True
  | some (.Err p) => decision cs p = none
  | some (.Ok poly) => poly.val ≠ [] ∧ PolyChoices cs poly.val ∧
      ∀ ρ n, ValueReads source (assignment cs ρ) id n → polyEval ρ poly.val = n

private def NodeValue (source : Kernel.verified_arena.Arena Kernel.level_ast.Univ) (ρ : U32 → Nat)
    (node : Kernel.level_ast.Univ) (n : Nat) : Prop :=
  match node with
  | .Zero => n = 0
  | .Param p => n = ρ p
  | .Succ j => ∃ m, ValueReads source ρ j m ∧ n = m + 1
  | .Max j k => ∃ a b, ValueReads source ρ j a ∧ ValueReads source ρ k b ∧ n = max a b
  | .IMax j k => ∃ a b, ValueReads source ρ j a ∧ ValueReads source ρ k b ∧
      n = if b = 0 then 0 else max a b

private theorem value_node {source ρ id n node} (hr : ValueReads source ρ id n)
    (hi : arenaCell source id.val = some node) : NodeValue source ρ node n := by
  cases hr <;> simp_all [NodeValue] <;> grind

private theorem merge_choices {cs lhs rhs out}
    (hl : PolyChoices cs lhs.val) (hr : PolyChoices cs rhs.val)
    (h : Kernel.verified_universe.merge lhs rhs = ok (some (), out)) : PolyChoices cs out.val := by
  have hm := (merge_loop_spec rhs lhs 0#usize out h).1
  intro p hp
  rcases hm _ hp with hp | hp
  · exact hl p hp
  · exact hr p (by simpa using hp)

/-- The generated normalizer is sound under every zero/positive branch assignment. -/
theorem normalize_spec (source : Kernel.verified_arena.Arena Kernel.level_ast.Univ)
    (cs : Slice (U32 × Bool)) :
    ∀ id out, Kernel.verified_universe.normalize source id cs = ok out →
      NormalizePost source id cs.val out := by
  partial_induct Kernel.verified_universe.normalize
  intro f ih id out h
  dsimp only at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  have hn' := (arenaCell_of_try_get hn).symm
  simp only [U32.cast_Usize_val_eq] at hn'
  cases node with
  | none => cases Result.ok_injective h; trivial
  | some node =>
    simp only at h
    cases node with
    | Zero =>
      simp only at h
      cases Result.ok_injective h
      refine ⟨by simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, Std.Array.make, alloc.vec.Vec.val], ?_, ?_⟩
      · simp [PolyChoices, alloc.slice.Slice.into_vec, Std.Array.to_slice, Std.Array.make, alloc.vec.Vec.val]
      · intro ρ n hr
        have hv := value_node hr hn'.symm
        simpa [NodeValue, polyEval, monoEval, alloc.slice.Slice.into_vec, Std.Array.to_slice,
          Std.Array.make, alloc.vec.Vec.val] using hv.symm
    | Param p =>
      simp only at h
      obtain ⟨d, hd, h⟩ := bind_eq_ok h
      have hd' : d = decision cs.val p := by simpa using choice_lookup_spec cs p 0#usize d hd
      cases d with
      | none =>
        obtain ⟨poly, hp, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hp' := vec_push_val hp
        simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at hp'
        refine ⟨by simp [hp'], ?_, ?_⟩
        · intro q hq
          simp only [hp', List.mem_singleton, Prod.mk.injEq, Option.some.injEq, and_true] at hq
          subst q
          exact hd'.symm
        · intro ρ n hr
          have hv := value_node hr hn'.symm
          simpa [NodeValue, hp', polyEval, monoEval, assignment, ← hd'] using hv.symm
      | some bit =>
        cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        all_goals
          obtain ⟨poly, hp, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have hp' := vec_push_val hp
          simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at hp'
          refine ⟨by simp [hp'], ?_, ?_⟩
        all_goals first
          | (solve | simp [PolyChoices, hp'])
          | intro ρ n hr
            have hv := value_node hr hn'.symm
            simpa [NodeValue, hp', polyEval, monoEval, assignment, ← hd'] using hv.symm
    | Succ child =>
      simp only at h
      split at h
      · cases Result.ok_injective h; trivial
      · obtain ⟨r, hr, h⟩ := bind_eq_ok h
        have hi := ih child r hr
        cases r with
        | none => cases Result.ok_injective h; trivial
        | some r =>
          cases r with
          | Err p => cases Result.ok_injective h; exact hi
          | Ok poly =>
            simp only at h
            obtain ⟨⟨o, s⟩, hs, h⟩ := bind_eq_ok h
            cases o with
            | none => cases Result.ok_injective h; trivial
            | some u =>
              cases Result.ok_injective h
              have hi' := increment_spec hi.1 hs
              refine ⟨hi'.1, ?_, ?_⟩
              · intro p hp
                have := hi'.2.1 _ hp
                simp at this
              · intro ρ n hr
                obtain ⟨m, hm, rfl⟩ := value_node hr hn'.symm
                simpa only [alloc.vec.Vec.val] using
                  (hi'.2.2 ρ).trans (congrArg (· + 1) (hi.2.2 ρ m hm))
    | Max a b =>
      simp only at h
      split at h
      · cases Result.ok_injective h; trivial
      · split at h
        · cases Result.ok_injective h; trivial
        · obtain ⟨r, hr, h⟩ := bind_eq_ok h
          have hi := ih a r hr
          cases r with
          | none => cases Result.ok_injective h; trivial
          | some r =>
            cases r with
            | Err p => cases Result.ok_injective h; exact hi
            | Ok left =>
              obtain ⟨r, hr, h⟩ := bind_eq_ok h
              have hi' := ih b r hr
              cases r with
              | none => cases Result.ok_injective h; trivial
              | some r =>
                cases r with
                | Err p => cases Result.ok_injective h; exact hi'
                | Ok right =>
                  obtain ⟨⟨o, result⟩, hm, h⟩ := bind_eq_ok h
                  cases o with
                  | none => cases Result.ok_injective h; trivial
                  | some u =>
                    cases Result.ok_injective h
                    have hm' := merge_loop_spec _ _ 0#usize _ hm
                    refine ⟨hm'.2.1 hi.1,
                      merge_choices hi.2.1 (by simpa [alloc.vec.Vec.deref] using hi'.2.1) hm, ?_⟩
                    intro ρ n hr
                    obtain ⟨x, y, hx, hy, rfl⟩ := value_node hr hn'.symm
                    simpa [alloc.vec.Vec.deref, hi.2.2 ρ x hx, hi'.2.2 ρ y hy] using hm'.2.2 ρ
    | IMax a b =>
      simp only at h
      split at h
      · cases Result.ok_injective h; trivial
      · split at h
        · cases Result.ok_injective h; trivial
        · obtain ⟨r, hr, h⟩ := bind_eq_ok h
          have hi := ih b r hr
          cases r with
          | none => cases Result.ok_injective h; trivial
          | some r =>
            cases r with
            | Err p => cases Result.ok_injective h; exact hi
            | Ok right =>
              obtain ⟨c, hc, h⟩ := bind_eq_ok h
              have hc' := classify_spec hc
              cases c with
              | Variable p =>
                cases Result.ok_injective h
                exact hi.2.1 p (by simpa [alloc.vec.Vec.deref] using hc')
              | Zero =>
                simp only at h
                cases Result.ok_injective h
                refine ⟨by simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, Std.Array.make, alloc.vec.Vec.val],
                  by simp [PolyChoices, alloc.slice.Slice.into_vec, Std.Array.to_slice, Std.Array.make, alloc.vec.Vec.val], ?_⟩
                intro ρ n hr
                obtain ⟨x, y, hx, hy, rfl⟩ := value_node hr hn'.symm
                have hy' := hi.2.2 ρ y hy
                have hz := hc' ρ
                simp [alloc.vec.Vec.deref] at hz
                have : y = 0 := hy'.symm.trans hz
                simp [this, polyEval, monoEval, alloc.slice.Slice.into_vec, Std.Array.to_slice,
                  Std.Array.make, alloc.vec.Vec.val]
              | Positive =>
                obtain ⟨r, hr, h⟩ := bind_eq_ok h
                have hi' := ih a r hr
                cases r with
                | none => cases Result.ok_injective h; trivial
                | some r =>
                  cases r with
                  | Err p => cases Result.ok_injective h; exact hi'
                  | Ok left =>
                    obtain ⟨⟨o, result⟩, hm, h⟩ := bind_eq_ok h
                    cases o with
                    | none => cases Result.ok_injective h; trivial
                    | some u =>
                      cases Result.ok_injective h
                      have hm' := merge_loop_spec _ _ 0#usize _ hm
                      refine ⟨hm'.2.1 hi'.1,
                        merge_choices hi'.2.1 (by simpa [alloc.vec.Vec.deref] using hi.2.1) hm, ?_⟩
                      intro ρ n hr
                      obtain ⟨x, y, hx, hy, rfl⟩ := value_node hr hn'.symm
                      have hy' := hi.2.2 ρ y hy
                      have hz := hc' ρ
                      simp [alloc.vec.Vec.deref, hy'] at hz
                      simp only [show y ≠ 0 by omega, ↓reduceIte]
                      simpa [alloc.vec.Vec.deref, hi'.2.2 ρ x hx, hy'] using hm'.2.2 ρ

end Leap.Refinement.Levels
