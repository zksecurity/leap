import LeapRefinement.Terms.ArenaWF
import Layered.Check.ArcLaw
import Layered.Check.InputPrefix
import Layered.Check.MapJournal
import Layered.Check.EnvNames
import Layered.Check.InternName

/-!
# Environment Transactions (`env.rs:229-267`)

`Environment::begin_transaction` freezes the name arenas and opens a checkpoint on the declaration
map, the name map and the name interner; `commit_transaction` closes it, and `rollback_transaction`
rolls the three maps back and truncates the name arenas to the length `begin_transaction` returned.
`EnvJournaled ev snaps` records the environments at the open checkpoints, outermost first: each map
is `Journaled` with their states over its unchanged flat base, and their name arenas are prefixes of
each other and of the current ones. Rollback then gives an environment that `EnvAgrees` with the
innermost checkpoint's, and commit one that agrees with the current environment.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Check

/-! ### Exclusive `Arc` borrows and arena truncation -/

theorem arc_exclusive_mut_ok {T : Type}
    (hArc : ∀ (x : alloc.sync.Arc T) (o : Option T) (back : Option T → alloc.sync.Arc T),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
        (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    {a : alloc.sync.Arc T} {t : T}
    {back : T → alloc.sync.Arc T} (h : verified_exclusive.arc_exclusive_mut a = Result.ok (t, back)) :
    t = a ∧ ∀ y, back y = y := by
  unfold verified_exclusive.arc_exclusive_mut at h
  obtain ⟨⟨o, gb⟩, hgm, h⟩ := bind_eq_ok h
  rcases hArc a o gb hgm with ⟨rfl, _⟩ | ⟨rfl, hback⟩
  · obtain ⟨_, hexp, _⟩ := bind_eq_ok h
    simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
  · obtain ⟨⟨t0, eb⟩, hexp, h⟩ := bind_eq_ok h
    simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
    rcases Prod.mk.inj (Result.ok_injective hexp) with ⟨rfl, rfl⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, fun y => hback y⟩

/-- `storage.Base.append` (within the length bound): the length grows by the tail's, the tail is
emptied, and the records land at the end of the materialized values (in memory) or of the flat
tail (mapped). -/
private theorem base_append_gen {α : Type} {b b' : storage.Base α} {tail tail' : alloc.vec.Vec α}
    (hbound : b.len.val + tail.val.length ≤ Usize.max)
    (h : storage.Base.append b tail = Result.ok (b', tail')) :
    b'.len.val = b.len.val + tail.val.length ∧ tail'.val = [] ∧
    ((b.flat = none ∧ b'.flat = none ∧ b'.values.val = b.values.val ++ tail.val) ∨
     (∃ fl t', b.flat = some fl ∧ b'.values = b.values ∧ b'.flat = some { fl with tail := t' } ∧
        t'.val = fl.tail.val ++ tail.val)) := by
  have hlen' := Leap.Refinement.Models.usize_wrapping_add_val b.len (alloc.vec.Vec.len tail) hbound
  unfold storage.Base.append at h
  cases hf : b.flat with
  | none =>
    simp only [hf, lift, bind_ok] at h
    obtain ⟨isEmp, hisEmp, h2⟩ := bind_eq_ok h
    have hisEmpEq : isEmp = b.values.val.isEmpty := by
      simp only [alloc.vec.Vec.is_empty] at hisEmp
      exact (Result.ok_injective hisEmp).symm
    subst hisEmpEq
    by_cases he : b.values.val.isEmpty = true
    · have hnil : b.values.val = [] := List.isEmpty_iff.mp he
      simp only [he, ↓reduceIte] at h2
      obtain ⟨_, _, h3⟩ := bind_eq_ok h2
      obtain ⟨_, _, h4⟩ := bind_eq_ok h3
      split at h4
      · simp only [core.mem.swap] at h4
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
        exact ⟨hlen', hnil, .inl ⟨rfl, rfl, by simp [hnil]⟩⟩
      · obtain ⟨⟨v1, t1⟩, happ, hret⟩ := bind_eq_ok h4
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        simp only [alloc.vec.Vec.append] at happ
        split at happ
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective happ)
          exact ⟨hlen', rfl, .inl ⟨rfl, rfl, by simp [alloc.vec.Vec.from_val]⟩⟩
        · simp at happ
    · have heFalse : b.values.val.isEmpty = false := Bool.eq_false_iff.mpr he
      simp only [heFalse, Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨⟨v1, t1⟩, happ, hret⟩ := bind_eq_ok h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      simp only [alloc.vec.Vec.append] at happ
      split at happ
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective happ)
        exact ⟨hlen', rfl, .inl ⟨rfl, rfl, by simp [alloc.vec.Vec.from_val]⟩⟩
      · simp at happ
  | some fl =>
    simp only [hf, lift, bind_ok] at h
    obtain ⟨isEmp, hisEmp, h2⟩ := bind_eq_ok h
    have hisEmpEq : isEmp = fl.tail.val.isEmpty := by
      simp only [alloc.vec.Vec.is_empty] at hisEmp
      exact (Result.ok_injective hisEmp).symm
    subst hisEmpEq
    by_cases he : fl.tail.val.isEmpty = true
    · have hnil : fl.tail.val = [] := List.isEmpty_iff.mp he
      simp only [he, ↓reduceIte] at h2
      obtain ⟨_, _, h3⟩ := bind_eq_ok h2
      obtain ⟨_, _, h4⟩ := bind_eq_ok h3
      split at h4
      · simp only [core.mem.swap] at h4
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
        exact ⟨hlen', hnil, .inr ⟨fl, tail, rfl, rfl, rfl, by simp [hnil]⟩⟩
      · obtain ⟨⟨v1, t1⟩, happ, hret⟩ := bind_eq_ok h4
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        simp only [alloc.vec.Vec.append] at happ
        split at happ
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective happ)
          exact ⟨hlen', rfl, .inr ⟨fl, _, rfl, rfl, rfl, by simp [alloc.vec.Vec.from_val]⟩⟩
        · simp at happ
    · have heFalse : fl.tail.val.isEmpty = false := Bool.eq_false_iff.mpr he
      simp only [heFalse, Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨⟨v1, t1⟩, happ, hret⟩ := bind_eq_ok h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      simp only [alloc.vec.Vec.append] at happ
      split at happ
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective happ)
        exact ⟨hlen', rfl, .inr ⟨fl, _, rfl, rfl, rfl, by simp [alloc.vec.Vec.from_val]⟩⟩
      · simp at happ

private theorem usize_max_lt' : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
  simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
  have : 0 < 2 ^ System.Platform.numBits := by positivity
  omega

private theorem usize_size_eq : UScalar.size .Usize = Usize.max + 1 := by
  simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
  have hpos : 0 < 2 ^ Usize.numBits := by positivity
  omega

/-- Below the sealed length a mapped base reads its pages and chunks, not its flat tail. -/
private theorem get_packed_lt_sealed {α : Type} (r : storage.PageRecord α) {b b' : storage.Base α}
    {fl : storage.Flat α} {t' : alloc.vec.Vec α} (hb : b.flat = some fl)
    (hb' : b'.flat = some { fl with tail := t' }) {i : Usize} (hi : i.val < fl.sealed_len.val) :
    storage.Base.get_packed r b' i = storage.Base.get_packed r b i := by
  have hni : ¬ (i ≥ fl.sealed_len) := by rw [ge_iff_le, UScalar.le_equiv]; omega
  unfold storage.Base.get_packed
  simp only [hb, hb', core.option.Option.as_ref, bind_ok, hni, ↓reduceIte]

/-- From the sealed length on, a mapped base reads its flat tail. -/
private theorem get_packed_ge_sealed {α : Type} (r : storage.PageRecord α) {b : storage.Base α}
    {fl : storage.Flat α} (hb : b.flat = some fl) {i : Usize} (hi : fl.sealed_len.val ≤ i.val) :
    storage.Base.get_packed r b i = Result.ok (fl.tail.val[i.val - fl.sealed_len.val]?) := by
  have hge : i ≥ fl.sealed_len := by rw [ge_iff_le, UScalar.le_equiv]; omega
  have hw : (Usize.wrapping_sub i fl.sealed_len).val = i.val - fl.sealed_len.val :=
    Leap.Refinement.Models.uscalar_wrapping_sub_val i fl.sealed_len hi
  unfold storage.Base.get_packed
  simp only [hb, core.option.Option.as_ref, bind_ok, hge, ↓reduceIte, lift, alloc.vec.Vec.deref,
    Slice.from_val, Leap.Refinement.Models.slice_get_usize_spec]
  rw [hw]

private theorem get_packed_none {α : Type} (r : storage.PageRecord α) {b : storage.Base α}
    (hb : b.flat = none) (i : Usize) : storage.Base.get_packed r b i = Result.ok none := by
  unfold storage.Base.get_packed
  simp [hb, core.option.Option.as_ref]

/-- `try_get` reads the materialized values, then the arena tail, then the packed base. -/
private theorem try_get_eq {α : Type} (r : storage.PageRecord α) (a : verified_arena.Arena α) (i : Usize) :
    verified_arena.Arena.try_get r a i =
      match a.base.values.val[i.val]? with
      | some x => Result.ok (some x)
      | none =>
        match a.tail.val[(core.num.Usize.wrapping_sub i a.base.len).val]? with
        | some y => Result.ok (some y)
        | none => storage.Base.get_packed r a.base i := by
  unfold verified_arena.Arena.try_get storage.Base.get_with_tail
  simp only [alloc.sync.Arc.deref, lift, bind_ok, Leap.Refinement.Models.slice_get_usize_spec,
    alloc.vec.Vec.deref, Slice.from_val]
  cases a.base.values.val[i.val]? with
  | some x => rfl
  | none =>
    simp only
    cases a.tail.val[(core.num.Usize.wrapping_sub i a.base.len).val]? <;> rfl

/-- `verified_arena.Arena.freeze` on a well-formed arena, in memory or mapped, keeps it well formed
with the same cells. -/
theorem arena_freeze_wf {α : Type} [Leap.EndStatement.ArenaRecord α]
    {a a' : verified_arena.Arena α} (hwf : Leap.Refinement.Terms.ArenaWF a)
    (h : verified_arena.Arena.freeze a = Result.ok (true, a')) :
    Leap.Refinement.Terms.ArenaWF a' ∧ arenaLen a' = arenaLen a ∧ arenaCell a' = arenaCell a := by
  unfold verified_arena.Arena.freeze at h
  obtain ⟨isEmp, hisEmp, h1⟩ := bind_eq_ok h
  have hisEmpEq : isEmp = a.tail.val.isEmpty := by
    simp only [alloc.vec.Vec.is_empty] at hisEmp
    exact (Result.ok_injective hisEmp).symm
  subst hisEmpEq
  by_cases he : a.tail.val.isEmpty = true
  · simp only [he, ↓reduceIte] at h1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    exact ⟨hwf, rfl, rfl⟩
  have heFalse : a.tail.val.isEmpty = false := Bool.eq_false_iff.mpr he
  simp only [heFalse, Bool.false_eq_true, ↓reduceIte] at h1
  by_cases hpriv : a.private = true
  · simp only [hpriv, ↓reduceIte] at h1
    cases (Prod.mk.inj (Result.ok_injective h1)).1
  simp only [Bool.eq_false_iff.mpr hpriv, Bool.false_eq_true, ↓reduceIte] at h1
  by_cases hlease : a.leases > 0#usize
  · simp only [hlease, ↓reduceIte] at h1
    cases (Prod.mk.inj (Result.ok_injective h1)).1
  simp only [hlease, ↓reduceIte] at h1
  obtain ⟨⟨base0, backEx⟩, hex, h2⟩ := bind_eq_ok h1
  unfold verified_exclusive.arc_exclusive_mut at hex
  obtain ⟨⟨o, back⟩, hgm, hex1⟩ := bind_eq_ok hex
  rcases arcGetMutLaw a.base o back hgm with ⟨rfl, _⟩ | ⟨rfl, hback⟩
  · obtain ⟨_, hexp, _⟩ := bind_eq_ok hex1
    simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
  obtain ⟨⟨t0, expBack⟩, hexp, hex2⟩ := bind_eq_ok hex1
  simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
  rcases Prod.mk.inj (Result.ok_injective hexp) with ⟨rfl, rfl⟩
  rcases Prod.mk.inj (Result.ok_injective hex2) with ⟨rfl, rfl⟩
  obtain ⟨⟨b1, v1⟩, happ, hret⟩ := bind_eq_ok h2
  have hlenA : arenaLen a = a.base.len.val + a.tail.val.length := rfl
  have hbd := hwf.bounded
  obtain ⟨hl1, hv1, hshape⟩ := base_append_gen (by omega) happ
  have ha' : a' = { base := b1, tail := v1, «private» := false, leases := a.leases } := by
    have := (Prod.mk.inj (Result.ok_injective hret)).2
    rw [← this]
    simp only [hback]
  subst ha'
  have hm := usize_size_eq
  have hlen' : arenaLen { base := b1, tail := v1, «private» := false, leases := a.leases } = arenaLen a := by
    simp only [arenaLen, hl1, hv1, List.length_nil]; omega
  have hlenB : a.base.len.val ≤ Usize.max := by scalar_tac
  -- the arena tail reads nothing below the base length
  have hwrap : ∀ i : Usize, i.val < a.base.len.val →
      a.tail.val[(core.num.Usize.wrapping_sub i a.base.len).val]? = none := by
    intro i hi
    have hiv : i.val ≤ Usize.max := by scalar_tac
    apply List.getElem?_eq_none
    rw [core.num.Usize.wrapping_sub_val_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have hsub : ∀ i : Usize, a.base.len.val ≤ i.val →
      (core.num.Usize.wrapping_sub i a.base.len).val = i.val - a.base.len.val := fun i hi =>
    Leap.Refinement.Models.uscalar_wrapping_sub_val i a.base.len hi
  -- `try_get` is unchanged at every index
  have key : ∀ idx : Usize, verified_arena.Arena.try_get ArenaRecord.record
      { base := b1, tail := v1, «private» := false, leases := a.leases } idx =
      verified_arena.Arena.try_get ArenaRecord.record a idx := by
    intro idx
    rw [try_get_eq, try_get_eq]
    simp only [hv1, List.getElem?_nil]
    rcases hshape with ⟨hf, hf1, hvals⟩ | ⟨fl, t', hf, hvals, hf1, ht'⟩
    · -- in memory: the values are exactly the base length long
      have hvl : a.base.values.val.length = a.base.len.val := by
        apply Nat.le_antisymm hwf.base.valuesLe
        by_contra hlt
        have hj : a.base.values.val.length < 2 ^ UScalarTy.Usize.numBits := by
          have := usize_max_lt'; omega
        obtain ⟨x, hx⟩ := hwf.cells a.base.values.val.length (by omega)
        have hc := Leap.Refinement.Terms.arenaCell_of_try_get (a := a)
          (i := Usize.ofNatCore _ hj) (o := none) (by
            rw [try_get_eq, Usize.ofNatCore_val_eq hj, List.getElem?_eq_none (Nat.le_refl _),
              hwrap _ (by rw [Usize.ofNatCore_val_eq hj]; omega), get_packed_none _ hf])
        rw [Usize.ofNatCore_val_eq hj, hx] at hc
        cases hc
      rw [hvals, get_packed_none _ hf1]
      by_cases h1 : idx.val < a.base.len.val
      · rw [List.getElem?_append_left (by omega)]
        obtain ⟨x, hx⟩ : ∃ x, a.base.values.val[idx.val]? = some x :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [hx]
      · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (show a.base.values.val.length ≤ idx.val by omega),
          hsub idx (by omega), hvl]
        cases a.tail.val[idx.val - a.base.len.val]? with
        | some y => rfl
        | none => rw [get_packed_none _ hf]
    · -- mapped: no materialized values, the flat tail carries the records up to the length
      obtain ⟨hps, hsl, hst, hv0, -, -, -⟩ := hwf.base.flatOK fl hf
      rw [hvals, hv0, List.getElem?_nil]
      simp only
      by_cases h1 : idx.val < a.base.len.val
      · rw [hwrap idx h1]
        by_cases h2 : idx.val < fl.sealed_len.val
        · exact get_packed_lt_sealed _ hf hf1 h2
        · rw [get_packed_ge_sealed _ hf1 (by simp; omega), get_packed_ge_sealed _ hf (by omega)]
          simp only [ht']
          rw [List.getElem?_append_left (by omega)]
      · rw [hsub idx (by omega), get_packed_ge_sealed _ hf1 (by simp; omega)]
        simp only [ht']
        rw [List.getElem?_append_right (by omega), show idx.val - fl.sealed_len.val - fl.tail.val.length =
          idx.val - a.base.len.val by omega]
        cases hy : a.tail.val[idx.val - a.base.len.val]? with
        | some y => rfl
        | none =>
          rw [get_packed_ge_sealed _ hf (by omega), List.getElem?_eq_none (by omega)]
  have hcell : arenaCell { base := b1, tail := v1, «private» := false, leases := a.leases } = arenaCell a :=
    funext fun i => Leap.Refinement.Terms.arenaCell_congr fun idx _ => key idx
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_, ?_, by omega⟩, hlen', hcell⟩
  · rw [hcell]; exact hwf.cells i (by omega)
  · rw [hcell]; exact hwf.past i (by omega)
  · rcases hshape with ⟨hf, hf1, hvals⟩ | ⟨fl, t', hf, hvals, hf1, ht'⟩
    · refine ⟨?_, fun _ => ?_, fun fl hfl => by simp [hf1] at hfl⟩
      · simp only [hvals, List.length_append, hl1]
        have := hwf.base.valuesLe
        omega
      · simp only [hvals, List.length_append, hl1]
        have := hwf.base.memLen hf
        omega
    · obtain ⟨hps, hsl, hst, hv0, hpg, hpages, hchunks⟩ := hwf.base.flatOK fl hf
      refine ⟨show b1.values.val.length ≤ b1.len.val by
        rw [hvals, hl1]; have := hwf.base.valuesLe; omega, fun h => (by rw [hf1] at h; cases h), fun fl' hfl' => ?_⟩
      rw [hf1] at hfl'
      cases hfl'
      exact ⟨hps, show fl.sealed_len.val ≤ b1.len.val by rw [hl1]; omega,
        show fl.sealed_len.val + t'.val.length = b1.len.val by rw [hl1, ht', List.length_append]; omega,
        by rw [hvals]; exact hv0, hpg, hpages, hchunks⟩

theorem arena_freeze_vals {α : Type} [Leap.EndStatement.ArenaRecord α] {a a' : verified_arena.Arena α}
    (hwf : ArenaWF a) (h : verified_arena.Arena.freeze a = Result.ok (true, a')) :
    ArenaWF a' ∧ arenaVals a' = arenaVals a := by
  obtain ⟨wf, _, cells⟩ := arena_freeze_wf hwf h
  exact ⟨wf, List.ext_getElem? fun k => by rw [← arenaCell_eq_vals wf, ← arenaCell_eq_vals hwf, cells]⟩

theorem take_min_len {β : Type} (l : List β) (n m : Nat) (hm : m = min n l.length) :
    l.take m = l.take n := by
  subst hm
  exact List.take_eq_take_min.symm

/-- Cutting a base to its first `n` cells (`Base::truncate`, `Base::split_off` after
`Base::can_rewind`), in memory or mapped above the sealed prefix. -/
theorem base_cut_shape {α : Type} {b b' : storage.Base α} {n : Usize}
    (hrw : storage.Base.can_rewind b n = Result.ok true)
    (hn : n.val ≤ b.len.val)
    (hcut : (b.flat = none → b'.values.val = b.values.val.take n.val ∧ b'.flat = none ∧
        b'.len.val = min b.len.val n.val) ∧
      ∀ fl, b.flat = some fl → ∀ i : Usize, Usize.checked_sub n fl.sealed_len = some i →
        b'.values = b.values ∧ ∃ t', b'.flat = some { fl with tail := t' } ∧
          t'.val = fl.tail.val.take i.val ∧ b'.len.val = min b.len.val n.val) :
    b'.len.val = n.val ∧
    ((b.flat = none ∧ b'.flat = none ∧ b'.values.val = b.values.val.take n.val) ∨
      (∃ fl t', b.flat = some fl ∧ b'.values = b.values ∧ b'.flat = some { fl with tail := t' } ∧
        fl.sealed_len.val ≤ n.val ∧ t'.val = fl.tail.val.take (n.val - fl.sealed_len.val))) := by
  cases hf : b.flat with
  | none =>
    obtain ⟨hv, hf', hl⟩ := hcut.1 hf
    exact ⟨by rw [hl]; omega, .inl ⟨rfl, hf', hv⟩⟩
  | some fl =>
    simp only [storage.Base.can_rewind, hf] at hrw
    have hge : fl.sealed_len.val ≤ n.val := by
      have := of_decide_eq_true (Result.ok_injective hrw)
      simpa [GE.ge, UScalar.le_equiv] using this
    have hcs := Usize.checked_sub_bv_spec n fl.sealed_len
    cases hco : Usize.checked_sub n fl.sealed_len with
    | none => simp only [hco] at hcs; omega
    | some z =>
      simp only [hco] at hcs
      obtain ⟨-, hz, -⟩ := hcs
      obtain ⟨hv, t', hf', ht', hl⟩ := hcut.2 fl hf z hco
      exact ⟨by rw [hl]; omega, .inr ⟨fl, t', rfl, hv, hf', hge, by rw [ht', hz]⟩⟩

/-- An arena no longer than a well-formed `a`, whose base is well formed and whose cells below its
length are `a`'s, is well formed and holds a prefix of `a`'s cells. -/
theorem arena_wf_of_cells {α : Type} [Leap.EndStatement.ArenaRecord α] {a a' : verified_arena.Arena α}
    (hwf : Leap.Refinement.Terms.ArenaWF a)
    (hb : Leap.Refinement.Terms.FlatBaseOK Leap.EndStatement.ArenaRecord.record a'.base)
    (hle : arenaLen a' ≤ arenaLen a) (hc : ∀ i < arenaLen a', arenaCell a' i = arenaCell a i) :
    Leap.Refinement.Terms.ArenaWF a' ∧ arenaVals a' = (arenaVals a).take (arenaLen a') := by
  have hw' : Leap.Refinement.Terms.ArenaWF a' :=
    ⟨fun i hi => by rw [hc i hi]; exact hwf.cells i (by omega),
      fun i hi => Leap.Refinement.Terms.arenaCell_past hb hi, hb, by have := hwf.bounded; omega⟩
  refine ⟨hw', List.ext_getElem? fun j => ?_⟩
  rw [← Leap.Refinement.Terms.arenaCell_eq_vals hw', List.getElem?_take]
  by_cases hj : j < arenaLen a'
  · rw [ite_eq_left hj, hc j hj, Leap.Refinement.Terms.arenaCell_eq_vals hwf]
  · rw [ite_eq_right hj, hw'.past j (by omega)]

/-- Cutting an arena's tail to a prefix keeps the cells below the new length. -/
theorem arena_tail_cut_cells {α : Type} [Leap.EndStatement.ArenaRecord α] {a a' : verified_arena.Arena α}
    (hwf : Leap.Refinement.Terms.ArenaWF a) (hbase : a'.base = a.base) {k : Nat}
    (ht : a'.tail.val = a.tail.val.take k) : ∀ i < arenaLen a', arenaCell a' i = arenaCell a i := by
  intro i hi
  have hbd := hwf.bounded
  have hlenA : arenaLen a = a.base.len.val + a.tail.val.length := rfl
  have hlenA' : arenaLen a' = a.base.len.val + (a.tail.val.take k).length := by
    change a'.base.len.val + a'.tail.val.length = _
    rw [hbase, ht]
  rw [List.length_take] at hlenA'
  refine Leap.Refinement.Terms.arenaCell_congr fun idx hidx => ?_
  rw [try_get_eq, try_get_eq, hbase, ht]
  cases a.base.values.val[idx.val]? with
  | some x => rfl
  | none =>
    simp only
    have hlen : a.base.len.val ≤ Usize.max := by scalar_tac
    have hw := core.num.Usize.wrapping_sub_val_eq idx a.base.len
    have hm := usize_size_eq
    by_cases hge : a.base.len.val ≤ idx.val
    · have hj : (core.num.Usize.wrapping_sub idx a.base.len).val = idx.val - a.base.len.val := by
        rw [hw, show idx.val + (UScalar.size .Usize - a.base.len.val) =
          (idx.val - a.base.len.val) + UScalar.size .Usize by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hj, List.getElem?_take, ite_eq_left (by omega)]
    · have hj : (core.num.Usize.wrapping_sub idx a.base.len).val =
          idx.val + (UScalar.size .Usize - a.base.len.val) := by
        rw [hw, Nat.mod_eq_of_lt (by omega)]
      rw [hj, List.getElem?_eq_none (show (a.tail.val.take k).length ≤ _ by rw [List.length_take]; omega),
        List.getElem?_eq_none (show a.tail.val.length ≤ _ by omega)]

/-- Cutting the base of an arena with an empty tail to its first `n` cells, in memory or mapped
above the sealed prefix, keeps the base well formed and the cells below `n`. -/
theorem arena_base_cut_cells {α : Type} [Leap.EndStatement.ArenaRecord α] {a a' : verified_arena.Arena α}
    (hwf : Leap.Refinement.Terms.ArenaWF a) (ht : a.tail.val = []) (ht' : a'.tail.val = []) {n : Nat}
    (hn : n ≤ a.base.len.val) (hl' : a'.base.len.val = n)
    (hshape : (a.base.flat = none ∧ a'.base.flat = none ∧ a'.base.values.val = a.base.values.val.take n) ∨
      (∃ fl t', a.base.flat = some fl ∧ a'.base.values = a.base.values ∧
        a'.base.flat = some { fl with tail := t' } ∧ fl.sealed_len.val ≤ n ∧
        t'.val = fl.tail.val.take (n - fl.sealed_len.val))) :
    Leap.Refinement.Terms.FlatBaseOK Leap.EndStatement.ArenaRecord.record a'.base ∧
      ∀ i < arenaLen a', arenaCell a' i = arenaCell a i := by
  have hlenA' : arenaLen a' = n := by
    change a'.base.len.val + a'.tail.val.length = n
    rw [hl', ht']; rfl
  rcases hshape with ⟨hf, hf1, hvals⟩ | ⟨fl, t', hf, hvals, hf1, hsn, htv⟩
  · have hml := hwf.base.memLen hf
    refine ⟨⟨by rw [hvals, hl', List.length_take]; omega,
      fun _ => by rw [hvals, hl', List.length_take]; omega,
      fun fl hfl => by rw [hf1] at hfl; cases hfl⟩, fun i hi => ?_⟩
    refine Leap.Refinement.Terms.arenaCell_congr fun idx hidx => ?_
    rw [try_get_eq, try_get_eq, hvals, List.getElem?_take, ite_eq_left (by omega), ht, ht']
    cases a.base.values.val[idx.val]? with
    | some x => rfl
    | none => simp only [List.getElem?_nil, get_packed_none _ hf, get_packed_none _ hf1]
  · obtain ⟨hps, hsl, hst, hv0, hpg, hpages, hchunks⟩ := hwf.base.flatOK fl hf
    refine ⟨⟨by rw [hvals, hv0]; simp, fun h => (by rw [hf1] at h; cases h), fun fl' hfl' => ?_⟩,
      fun i hi => ?_⟩
    · rw [hf1] at hfl'
      cases hfl'
      exact ⟨hps, by rw [hl']; exact hsn,
        show fl.sealed_len.val + t'.val.length = a'.base.len.val by rw [hl', htv, List.length_take]; omega,
        by rw [hvals]; exact hv0, hpg, hpages, hchunks⟩
    · refine Leap.Refinement.Terms.arenaCell_congr fun idx hidx => ?_
      rw [try_get_eq, try_get_eq, hvals, ht, ht']
      cases a.base.values.val[idx.val]? with
      | some x => rfl
      | none =>
        simp only [List.getElem?_nil]
        by_cases hs : idx.val < fl.sealed_len.val
        · exact get_packed_lt_sealed _ hf hf1 hs
        · rw [get_packed_ge_sealed _ hf (by omega), get_packed_ge_sealed _ hf1 (show fl.sealed_len.val ≤ idx.val by omega)]
          dsimp only
          rw [htv, List.getElem?_take, ite_eq_left (by omega)]

/-- A successful `Arena::truncate` (`verified_arena.rs`) keeps the first `n` cells of an in-memory
arena. -/
theorem arena_truncate_vals {α : Type} [Leap.EndStatement.ArenaRecord α] {a a' : verified_arena.Arena α} {n : Usize}
    (hwf : ArenaWF a) (h : verified_arena.Arena.truncate a n = Result.ok (true, a')) :
    ArenaWF a' ∧ arenaVals a' = (arenaVals a).take n.val := by
  have hbd := hwf.bounded
  have hlenA : arenaLen a = a.base.len.val + a.tail.val.length := rfl
  have hvl := Leap.Refinement.Terms.arenaVals_length hwf
  unfold verified_arena.Arena.truncate at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok, storage.Base.impl.len] at h
  split at h
  · rename_i hge
    have hge' : a.base.len.val ≤ n.val := by simpa [GE.ge, UScalar.le_equiv] using hge
    have hsub : (n.wrapping_sub a.base.len).val = n.val - a.base.len.val :=
      Leap.Refinement.Models.uscalar_wrapping_sub_val n a.base.len hge'
    simp only [alloc.vec.Vec.truncate, bind_ok] at h
    obtain ⟨-, ha'⟩ := Prod.mk.inj (Result.ok_injective h)
    have hbase : a'.base = a.base := by rw [← ha']
    have ht : a'.tail.val = a.tail.val.take (n.val - a.base.len.val) := by
      rw [← ha']; simp [alloc.vec.Vec.from_val, hsub]
    have hlen : arenaLen a' = min n.val (arenaLen a) := by
      change a'.base.len.val + a'.tail.val.length = _
      rw [hbase, ht, List.length_take]
      omega
    obtain ⟨hw', hv'⟩ := arena_wf_of_cells hwf (by rw [hbase]; exact hwf.base) (by omega)
      (arena_tail_cut_cells hwf hbase ht)
    exact ⟨hw', by rw [hv', take_min_len _ _ _ (by rw [hvl]; exact hlen)]⟩
  · rename_i hlt
    have hlt' : n.val < a.base.len.val := by simpa [GE.ge, UScalar.le_equiv] using hlt
    split at h
    · cases Result.ok_injective h
    · obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      simp only [alloc.vec.Vec.is_empty] at hb1
      cases Result.ok_injective hb1
      split at h
      · rename_i hemp
        have htail : a.tail.val = [] := List.isEmpty_iff.mp hemp
        split at h
        · cases Result.ok_injective h
        · obtain ⟨⟨base, back⟩, hex, h⟩ := bind_eq_ok h
          obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok arcBaseGetMutLaw hex
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          split at h
          · rename_i hb2t
            subst hb2t
            obtain ⟨base1, htr, h⟩ := bind_eq_ok h
            obtain ⟨-, ha'⟩ := Prod.mk.inj (Result.ok_injective h)
            have hbase' : a'.base = base1 := by rw [← ha', hback]
            have ht' : a'.tail.val = [] := by rw [← ha']; exact htail
            obtain ⟨hl', hshape⟩ := base_cut_shape (b' := base1) hb2 (by omega) ⟨fun hf => by
                simp only [storage.Base.truncate, hf, alloc.vec.Vec.truncate, bind_ok, lift,
                  core.cmp.impls.OrdUsize.min] at htr
                cases Result.ok_injective htr
                refine ⟨by simp [alloc.vec.Vec.from_val], rfl, ?_⟩
                split <;> simp_all [UScalar.lt_equiv]
                omega,
              fun fl hf i hi => by
                simp only [storage.Base.truncate, hf, bind_ok, lift, hi, core.option.Option.expect,
                  ofOption, alloc.vec.Vec.truncate, core.cmp.impls.OrdUsize.min] at htr
                cases Result.ok_injective htr
                refine ⟨rfl, _, rfl, by simp [alloc.vec.Vec.from_val], ?_⟩
                split <;> simp_all [UScalar.lt_equiv]
                omega⟩
            rw [← hbase'] at hl' hshape
            obtain ⟨hb', hc⟩ := arena_base_cut_cells hwf htail ht' (by omega) hl' hshape
            have hlen : arenaLen a' = n.val := by
              change a'.base.len.val + a'.tail.val.length = _
              rw [hl', ht']; rfl
            obtain ⟨hw', hv'⟩ := arena_wf_of_cells hwf hb' (by omega) hc
            exact ⟨hw', by rw [hv', hlen]⟩
          · cases (Prod.mk.inj (Result.ok_injective h)).1
      · cases Result.ok_injective h
/-! ### Keys -/

theorem lawfulKey_u32 : LawfulKey core.cmp.EqU32 core.clone.CloneU32 := ⟨lawfulEq_u32, fun _ => rfl⟩

theorem lawfulKey_arcStr :
    LawfulKey (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq) (core.clone.CloneArc Str) :=
  ⟨lawfulEq_arcStr, fun _ => rfl⟩

theorem lawfulKey_nameKey : LawfulKey env.NameKey.Insts.CoreCmpEq env.NameKey.Insts.CoreCloneClone :=
  ⟨lawfulEq_nameKey, fun k => by
    cases k <;> simp [env.NameKey.Insts.CoreCloneClone.clone, lift, alloc.sync.Arc.clone]⟩

/-! ### The environment's checkpoints -/

/-- Two environments with the same lookups: the same declaration map, name map and name interner
states over the same flat bases, and the same name arenas. -/
def EnvAgrees (ev e : env.Environment) : Prop :=
  mapSnap ev.decls = mapSnap e.decls ∧ ev.decls.flat = e.decls.flat ∧
    mapSnap ev.name_map = mapSnap e.name_map ∧ ev.name_map.flat = e.name_map.flat ∧
    mapSnap ev.name_intern = mapSnap e.name_intern ∧ ev.name_intern.flat = e.name_intern.flat ∧
    arenaVals ev.names = arenaVals e.names ∧ arenaVals ev.name_keys = arenaVals e.name_keys

/-- The environments at the open checkpoints of `ev`, outermost first: its maps are journaled with
their states over unchanged flat bases, and their name arenas extend one another up to `ev`'s. -/
def EnvJournaled (ev : env.Environment) (snaps : List env.Environment) : Prop :=
  Journaled ev.decls (snaps.map fun e => mapSnap e.decls) ∧ (∀ e ∈ snaps, e.decls.flat = ev.decls.flat) ∧
    Journaled ev.name_map (snaps.map fun e => mapSnap e.name_map) ∧
    (∀ e ∈ snaps, e.name_map.flat = ev.name_map.flat) ∧
    Journaled ev.name_intern (snaps.map fun e => mapSnap e.name_intern) ∧
    (∀ e ∈ snaps, e.name_intern.flat = ev.name_intern.flat) ∧
    (snaps ++ [ev]).Pairwise NamesPrefix

theorem namesPrefix_congr {e x y : env.Environment} (hx : NamesPrefix e x)
    (hN : arenaVals y.names = arenaVals x.names) (hK : arenaVals y.name_keys = arenaVals x.name_keys) :
    NamesPrefix e y := by
  unfold NamesPrefix at *
  rw [hN, hK]
  exact hx

theorem pairwise_snoc_replace {l : List env.Environment} {x y : env.Environment}
    (h : (l ++ [x]).Pairwise NamesPrefix)
    (hN : arenaVals y.names = arenaVals x.names) (hK : arenaVals y.name_keys = arenaVals x.name_keys) :
    (l ++ [y]).Pairwise NamesPrefix := by
  obtain ⟨hl, -, hlx⟩ := List.pairwise_append.mp h
  refine List.pairwise_append.mpr ⟨hl, List.pairwise_singleton _ _, fun z hz w hw => ?_⟩
  rw [List.mem_singleton] at hw
  subst hw
  exact namesPrefix_congr (hlx z hz x (List.mem_singleton_self x)) hN hK

/-- `Environment::begin_transaction` opens a checkpoint at the current environment and returns the
length of its name arena. -/
theorem env_begin_journaled {ev ev' : env.Environment} {n : Usize}
    {snaps : List env.Environment} (hj : EnvJournaled ev snaps) (hwfN : ArenaWF ev.names)
    (hwfK : ArenaWF ev.name_keys) (h : env.Environment.begin_transaction ev = Result.ok (.Ok n, ev')) :
    EnvJournaled ev' (snaps ++ [ev]) ∧ EnvAgrees ev' ev ∧ n.val = arenaLen ev.names ∧
      ArenaWF ev'.names ∧ ArenaWF ev'.name_keys ∧ ev'.checking_cache = none := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold env.Environment.begin_transaction at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  obtain ⟨⟨b2, a⟩, hfr, h⟩ := bind_eq_ok h
  obtain ⟨_, hb2, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hb2] at hfr
  obtain ⟨⟨b3, a1⟩, hfr1, h⟩ := bind_eq_ok h
  obtain ⟨_, hb3, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hb3] at hfr1
  obtain ⟨⟨m, back⟩, hex, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok arcGetMutLaw hex
  obtain ⟨md, hmd, h⟩ := bind_eq_ok h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback1⟩ := arc_exclusive_mut_ok arcGetMutLaw hex1
  obtain ⟨mn, hmn, h⟩ := bind_eq_ok h
  obtain ⟨mi, hmi, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨hn, hev⟩ := Prod.mk.inj (Result.ok_injective h)
  cases hn
  obtain ⟨hwfA, hvA⟩ := arena_freeze_vals hwfN hfr
  obtain ⟨hwfA1, hvA1⟩ := arena_freeze_vals hwfK hfr1
  have hD : ev'.decls = md := by rw [← hev, hback]
  have hM : ev'.name_map = mn := by rw [← hev, hback1]
  have hI : ev'.name_intern = mi := by rw [← hev]
  have hN : ev'.names = a := by rw [← hev]
  have hK : ev'.name_keys = a1 := by rw [← hev]
  obtain ⟨hjd', hsd, hfd'⟩ := journaled_begin _ _ _ hjd hmd
  obtain ⟨hjn', hsn, hfn'⟩ := journaled_begin _ _ _ hjn hmn
  obtain ⟨hji', hsi, hfi'⟩ := journaled_begin _ _ _ hji hmi
  have hlen : n.val = arenaLen ev.names := by
    rw [arena_len_of_bounded hwfA.bounded hi, ← arenaVals_length hwfA, hvA, arenaVals_length hwfN]
  have hvN' : arenaVals ev'.names = arenaVals ev.names := by rw [hN, hvA]
  have hvK' : arenaVals ev'.name_keys = arenaVals ev.name_keys := by rw [hK, hvA1]
  have cache : ev'.checking_cache = none := by rw [← hev]
  unfold EnvJournaled EnvAgrees
  rw [hD, hM, hI, hN, hK]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨hsd, hfd', hsn, hfn', hsi, hfi', hvA, hvA1⟩, ?_, hwfA, hwfA1, cache⟩
  · simpa only [List.map_append, List.map_cons, List.map_nil] using hjd'
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rw [hfd e he, hfd']
    · rw [List.mem_singleton] at he; subst he; exact hfd'.symm
  · simpa only [List.map_append, List.map_cons, List.map_nil] using hjn'
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rw [hfn e he, hfn']
    · rw [List.mem_singleton] at he; subst he; exact hfn'.symm
  · simpa only [List.map_append, List.map_cons, List.map_nil] using hji'
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rw [hfi e he, hfi']
    · rw [List.mem_singleton] at he; subst he; exact hfi'.symm
  · refine List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, fun z hz w hw => ?_⟩
    rw [List.mem_singleton] at hw
    rw [hw]
    rcases List.mem_append.mp hz with hz | hz
    · exact namesPrefix_congr ((List.pairwise_append.mp hpw).2.2 z hz ev (List.mem_singleton_self ev)) hvN' hvK'
    · rw [List.mem_singleton] at hz
      rw [hz]
      exact ⟨⟨[], by rw [hvN', List.append_nil]⟩, ⟨[], by rw [hvK', List.append_nil]⟩⟩
  · exact hlen

/-- `Environment::commit_transaction` closes the innermost checkpoint and keeps the environment's
lookups. -/
theorem env_commit_journaled {ev ev' e0 : env.Environment}
    {snaps : List env.Environment} (hj : EnvJournaled ev (snaps ++ [e0]))
    (h : env.Environment.commit_transaction ev = Result.ok ev') :
    EnvJournaled ev' snaps ∧ EnvAgrees ev' ev ∧ ev'.names = ev.names ∧ ev'.name_keys = ev.name_keys ∧
      ev'.checking_cache = ev.checking_cache := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold env.Environment.commit_transaction at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m, back⟩, hex, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok arcGetMutLaw hex
  obtain ⟨md, hmd, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback1⟩ := arc_exclusive_mut_ok arcGetMutLaw hex1
  obtain ⟨mn, hmn, h⟩ := bind_eq_ok h
  obtain ⟨mi, hmi, h⟩ := bind_eq_ok h
  have hev := Result.ok_injective h
  have hD : ev'.decls = md := by rw [← hev, hback]
  have hM : ev'.name_map = mn := by rw [← hev, hback1]
  have hI : ev'.name_intern = mi := by rw [← hev]
  have hN : ev'.names = ev.names := by rw [← hev]
  have hK : ev'.name_keys = ev.name_keys := by rw [← hev]
  have hC : ev'.checking_cache = ev.checking_cache := by rw [← hev]
  simp only [List.map_append, List.map_cons, List.map_nil] at hjd hjn hji
  obtain ⟨hjd', hsd, hfd'⟩ := journaled_commit _ _ _ hjd hmd
  obtain ⟨hjn', hsn, hfn'⟩ := journaled_commit _ _ _ hjn hmn
  obtain ⟨hji', hsi, hfi'⟩ := journaled_commit _ _ _ hji hmi
  unfold EnvJournaled EnvAgrees
  rw [hD, hM, hI, hN, hK]
  refine ⟨⟨hjd', fun e he => ?_, hjn', fun e he => ?_, hji', fun e he => ?_, ?_⟩,
    ⟨hsd, hfd', hsn, hfn', hsi, hfi', rfl, rfl⟩, rfl, rfl, hC⟩
  · rw [hfd', hfd e (List.mem_append_left _ he)]
  · rw [hfn', hfn e (List.mem_append_left _ he)]
  · rw [hfi', hfi e (List.mem_append_left _ he)]
  · have hsub : (snaps ++ [ev]).Sublist (snaps ++ [e0] ++ [ev]) :=
      List.Sublist.append_right (List.sublist_append_left _ _) _
    exact pairwise_snoc_replace (hpw.sublist hsub) (by rw [hN]) (by rw [hK])

/-- `Environment::rollback_transaction` to the name-arena length of the innermost checkpoint gives an
environment that agrees with that checkpoint's, and closes it. -/
theorem env_rollback_journaled {ev ev' e0 : env.Environment} {n : Usize}
    {snaps : List env.Environment} (hj : EnvJournaled ev (snaps ++ [e0])) (hwfN : ArenaWF ev.names)
    (hwfK : ArenaWF ev.name_keys) (hn : n.val = (arenaVals e0.names).length)
    (hnk : n.val = (arenaVals e0.name_keys).length)
    (h : env.Environment.rollback_transaction ev n = Result.ok ev') :
    EnvJournaled ev' snaps ∧ EnvAgrees ev' e0 ∧ ArenaWF ev'.names ∧ ArenaWF ev'.name_keys ∧
      ev'.checking_cache = none := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold env.Environment.rollback_transaction at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, i1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m, back⟩, hex, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok arcGetMutLaw hex
  obtain ⟨md, hmd, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i2, i3⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback1⟩ := arc_exclusive_mut_ok arcGetMutLaw hex1
  obtain ⟨mn, hmn, h⟩ := bind_eq_ok h
  obtain ⟨mi, hmi, h⟩ := bind_eq_ok h
  obtain ⟨⟨b2, a⟩, hfr, h⟩ := bind_eq_ok h
  obtain ⟨_, hb2, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hb2] at hfr
  obtain ⟨⟨b3, a1⟩, hfr1, h⟩ := bind_eq_ok h
  obtain ⟨_, hb3, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hb3] at hfr1
  obtain ⟨⟨b4, a2⟩, htr, h⟩ := bind_eq_ok h
  obtain ⟨_, hb4, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hb4] at htr
  obtain ⟨⟨b5, a3⟩, htr1, h⟩ := bind_eq_ok h
  obtain ⟨_, hb5, h⟩ := bind_eq_ok h
  rw [Layered.Terms.massert_ok hb5] at htr1
  have hev := Result.ok_injective h
  obtain ⟨hwfA, hvA⟩ := arena_freeze_vals hwfN hfr
  obtain ⟨hwfA1, hvA1⟩ := arena_freeze_vals hwfK hfr1
  obtain ⟨hwfA2, hvA2⟩ := arena_truncate_vals hwfA htr
  obtain ⟨hwfA3, hvA3⟩ := arena_truncate_vals hwfA1 htr1
  have hD : ev'.decls = md := by rw [← hev, hback]
  have hM : ev'.name_map = mn := by rw [← hev, hback1]
  have hI : ev'.name_intern = mi := by rw [← hev]
  have hN : ev'.names = a2 := by rw [← hev]
  have hK : ev'.name_keys = a3 := by rw [← hev]
  have hC : ev'.checking_cache = none := by rw [← hev]
  simp only [List.map_append, List.map_cons, List.map_nil] at hjd hjn hji
  obtain ⟨hjd', hsd, hfd'⟩ := journaled_rollback _ _ _ _ lawfulKey_u32 hjd hmd
  obtain ⟨hjn', hsn, hfn'⟩ := journaled_rollback _ _ _ _ lawfulKey_arcStr hjn hmn
  obtain ⟨hji', hsi, hfi'⟩ := journaled_rollback _ _ _ _ lawfulKey_nameKey hji hmi
  have hp0 : NamesPrefix e0 ev :=
    (List.pairwise_append.mp hpw).2.2 e0 (List.mem_append_right _ (List.mem_singleton_self e0)) ev
      (List.mem_singleton_self ev)
  have hvN : arenaVals a2 = arenaVals e0.names := by
    rw [hvA2, hvA, hn]
    exact (List.prefix_iff_eq_take.mp hp0.1).symm
  have hvK : arenaVals a3 = arenaVals e0.name_keys := by
    rw [hvA3, hvA1, hnk]
    exact (List.prefix_iff_eq_take.mp hp0.2).symm
  have hvN' : arenaVals ev'.names = arenaVals e0.names := by rw [hN, hvN]
  have hvK' : arenaVals ev'.name_keys = arenaVals e0.name_keys := by rw [hK, hvK]
  unfold EnvJournaled EnvAgrees
  rw [hD, hM, hI, hN, hK]
  refine ⟨⟨hjd', fun e he => ?_, hjn', fun e he => ?_, hji', fun e he => ?_, ?_⟩,
    ⟨hsd, ?_, hsn, ?_, hsi, ?_, hvN, hvK⟩, hwfA2, hwfA3, hC⟩
  · rw [hfd', hfd e (List.mem_append_left _ he)]
  · rw [hfn', hfn e (List.mem_append_left _ he)]
  · rw [hfi', hfi e (List.mem_append_left _ he)]
  · have hsub : (snaps ++ [e0]).Sublist (snaps ++ [e0] ++ [ev]) := List.sublist_append_left _ _
    exact pairwise_snoc_replace (hpw.sublist hsub) hvN' hvK'
  · rw [hfd', hfd e0 (List.mem_append_right _ (List.mem_singleton_self e0))]
  · rw [hfn', hfn e0 (List.mem_append_right _ (List.mem_singleton_self e0))]
  · rw [hfi', hfi e0 (List.mem_append_right _ (List.mem_singleton_self e0))]


/-! ### The environment's writers keep the checkpoints -/

theorem pairwise_snoc_extend {l : List env.Environment} {x y : env.Environment}
    (h : (l ++ [x]).Pairwise NamesPrefix) (hxy : NamesPrefix x y) : (l ++ [y]).Pairwise NamesPrefix := by
  obtain ⟨hl, -, hlx⟩ := List.pairwise_append.mp h
  refine List.pairwise_append.mpr ⟨hl, List.pairwise_singleton _ _, fun z hz w hw => ?_⟩
  rw [List.mem_singleton] at hw
  subst hw
  obtain ⟨h1, h2⟩ := hlx z hz x (List.mem_singleton_self x)
  exact ⟨h1.trans hxy.1, h2.trans hxy.2⟩

theorem name_map_mut_decls {ev : env.Environment} {m : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    (h : env.Environment.name_map_mut ev = Result.ok (m, back)) (m' : storage.Map (alloc.sync.Arc Str) U32) :
    (back m').decls = ev.decls := by
  unfold env.Environment.name_map_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.sync.Arc.make_mut at hmm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
  rfl

/-- Outside any transaction the environment's journal is empty. -/
theorem EnvJournaled.nil {ev : env.Environment} (hd : ev.decls.undo = none) (hn : ev.name_map.undo = none)
    (hi : ev.name_intern.undo = none) : EnvJournaled ev ([] : List _) :=
  ⟨(journaled_none hd).mpr rfl, fun _ h => (by cases h), (journaled_none hn).mpr rfl, fun _ h => (by cases h),
    (journaled_none hi).mpr rfl, fun _ h => (by cases h), List.pairwise_singleton _ _⟩

theorem map_default_undo {K V : Type} {m : storage.Map K V}
    (h : storage.Map.Insts.CoreDefaultDefault.default K V = Result.ok m) : m.undo = none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, -, h1⟩ := bind_eq_ok h
  obtain ⟨_, -, h2⟩ := bind_eq_ok h1
  cases Result.ok_injective h2
  rfl

theorem env_default_undo {ev : env.Environment} (h : env.Environment.Insts.CoreDefaultDefault.default = Result.ok ev) :
    ev.decls.undo = none ∧ ev.name_map.undo = none ∧ ev.name_intern.undo = none := by
  unfold env.Environment.Insts.CoreDefaultDefault.default at h
  obtain ⟨decls, declsRun, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨names, namesRun, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨interner, internerRun, h⟩ := bind_eq_ok h
  iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold alloc.sync.Arc.default at declsRun namesRun
  exact ⟨map_default_undo declsRun, map_default_undo namesRun, map_default_undo internerRun⟩

/-- `Environment::new` (`env.rs:308-315`) has an empty journal. -/
theorem env_new_journaled {ev : env.Environment} (h : env.Environment.new = Result.ok ev) : EnvJournaled ev ([] : List _) := by
  unfold env.Environment.new at h
  obtain ⟨e, he, h1⟩ := bind_eq_ok h
  obtain ⟨a, -, h2⟩ := bind_eq_ok h1
  obtain ⟨a1, -, h3⟩ := bind_eq_ok h2
  obtain ⟨a2, -, h4⟩ := bind_eq_ok h3
  obtain ⟨m, hm, h5⟩ := bind_eq_ok h4
  obtain ⟨⟨m1, back⟩, hnm, h6⟩ := bind_eq_ok h5
  simp only [alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at h6
  obtain ⟨m2, hm2, h7⟩ := bind_eq_ok h6
  cases Result.ok_injective h7
  obtain ⟨hd, hn, hi⟩ := env_default_undo he
  obtain ⟨hm1, hb2⟩ := name_map_mut_eq hnm
  obtain ⟨hmap, -, -, hint⟩ := hb2 m2
  have hdec := name_map_mut_decls hnm m2
  refine EnvJournaled.nil (by rw [hdec]; exact hd) ?_ ?_
  · rw [hmap]
    exact (map_insert_undo_none _ _ _ _ (by rw [hm1]; exact hn) hm2).1
  · rw [hint]
    exact (map_insert_undo_none _ _ _ _ hi hm).1

theorem name_map_mut_cache {ev : env.Environment} {m : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    (h : env.Environment.name_map_mut ev = Result.ok (m, back)) (m' : storage.Map (alloc.sync.Arc Str) U32) :
    (back m').checking_cache = none := by
  unfold env.Environment.name_map_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

/-- `Environment::new` has no checking cache. -/
theorem env_new_cache {ev : env.Environment} (h : env.Environment.new = Result.ok ev) : ev.checking_cache = none := by
  unfold env.Environment.new at h
  obtain ⟨e, -, h1⟩ := bind_eq_ok h
  obtain ⟨a, -, h2⟩ := bind_eq_ok h1
  obtain ⟨a1, -, h3⟩ := bind_eq_ok h2
  obtain ⟨a2, -, h4⟩ := bind_eq_ok h3
  obtain ⟨m, -, h5⟩ := bind_eq_ok h4
  obtain ⟨⟨m1, back⟩, hnm, h6⟩ := bind_eq_ok h5
  simp only [alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from, bind_ok] at h6
  obtain ⟨m2, -, h7⟩ := bind_eq_ok h6
  cases Result.ok_injective h7
  exact name_map_mut_cache hnm m2

/-- An extension of a well-formed in-memory arena extends its cells as a list. -/
theorem arenaVals_prefix_of_extends {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (hwa : ArenaWF a)
    (hwb : ArenaWF b) (hx : ArenaExtends a b) : arenaVals a <+: arenaVals b := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take]
  split
  · rename_i hi
    obtain ⟨x, hx'⟩ : ∃ x, (arenaVals a)[i]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
    rw [hx']
    rw [← arenaCell_eq_vals hwa] at hx'
    rw [← arenaCell_eq_vals hwb, hx i x hx']
  · rename_i hi
    exact List.getElem?_eq_none (by omega)


theorem EnvJournaled.congr {ev ev' : env.Environment} {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (hd : ev'.decls = ev.decls) (hm : ev'.name_map = ev.name_map) (hi : ev'.name_intern = ev.name_intern)
    (hn : ev'.names = ev.names) (hk : ev'.name_keys = ev.name_keys) : EnvJournaled ev' snaps := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold EnvJournaled
  rw [hd, hm, hi]
  exact ⟨hjd, hfd, hjn, hfn, hji, hfi, pairwise_snoc_replace hpw (by rw [hn]) (by rw [hk])⟩

/-- A push preserves the entire old prefix even when its length equals `Usize.max`. -/
private theorem arena_push_prefix {α : Type} [ArenaRecord α] {a a' : verified_arena.Arena α} {x : α}
    (wf : ArenaWF a) (run : verified_arena.Arena.push a x = .ok a') : arenaVals a <+: arenaVals a' := by
  unfold verified_arena.Arena.push at run
  obtain ⟨tail, push, out⟩ := bind_eq_ok run
  have vals : tail.val = a.tail.val ++ [x] := vec_push_val push
  cases Result.ok_injective out
  have len : arenaLen { a with tail := tail } = arenaLen a + 1 := by
    change a.base.len.val + tail.val.length = a.base.len.val + a.tail.val.length + 1
    simp only [vals, List.length_append, List.length_singleton, Nat.add_assoc]
  have keep : ∀ i < arenaLen a, arenaCell { a with tail := tail } i = arenaCell a i := by
    intro i hi
    apply arenaCell_congr
    intro idx hidx
    have bound := wf.bounded
    change a.base.len.val + a.tail.val.length ≤ Usize.max at bound
    change i < a.base.len.val + a.tail.val.length at hi
    have bi : idx.val ≤ Usize.max := by scalar_tac
    have bb : a.base.len.val ≤ Usize.max := by scalar_tac
    have size : UScalar.size .Usize = Usize.max + 1 := by
      simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
      have : 0 < 2 ^ Usize.numBits := by positivity
      omega
    have same : tail.val[(core.num.Usize.wrapping_sub idx a.base.len).val]? =
        a.tail.val[(core.num.Usize.wrapping_sub idx a.base.len).val]? := by
      rw [core.num.Usize.wrapping_sub_val_eq, size, vals]
      by_cases ge : a.base.len.val ≤ idx.val
      · have wrap : (idx.val + (Usize.max + 1 - a.base.len.val)) % (Usize.max + 1) =
            idx.val - a.base.len.val := by
          rw [show idx.val + (Usize.max + 1 - a.base.len.val) =
            (idx.val - a.base.len.val) + (Usize.max + 1) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [wrap, List.getElem?_append_left (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega), List.getElem?_eq_none, List.getElem?_eq_none]
        all_goals (try simp only [List.length_append, List.length_singleton]); omega
    unfold verified_arena.Arena.try_get storage.Base.get_with_tail
    simp only [alloc.sync.Arc.deref, lift, bind_ok, Leap.Refinement.Models.slice_get_usize_spec,
      alloc.vec.Vec.deref, Slice.from_val, same]
  unfold arenaVals
  rw [len, List.range_succ, List.filterMap_append]
  have eq : (List.range (arenaLen a)).filterMap (arenaCell { a with tail := tail }) =
      (List.range (arenaLen a)).filterMap (arenaCell a) := by
    apply List.filterMap_congr
    intro n hn
    exact keep n (List.mem_range.mp hn)
  rw [eq]
  exact List.prefix_append _ _

private theorem EnvJournaled.names_write {ev ev' : env.Environment} {snaps : List env.Environment}
    (hj : EnvJournaled ev snaps) (hd : ev'.decls = ev.decls) (hi : ev'.name_intern = ev.name_intern)
    (hn : NamesPrefix ev ev')
    (write : Journaled ev.name_map (snaps.map fun e => mapSnap e.name_map) →
      Journaled ev'.name_map (snaps.map fun e => mapSnap e.name_map) ∧ ev'.name_map.flat = ev.name_map.flat) :
    EnvJournaled ev' snaps := by
  obtain ⟨hjd, hfd, hjm, hfm, hji, hfi, hpw⟩ := hj
  obtain ⟨journal, flat⟩ := write hjm
  unfold EnvJournaled
  rw [hd, hi]
  exact ⟨hjd, hfd, journal, fun e he => (hfm e he).trans flat.symm, hji, hfi, pairwise_snoc_extend hpw hn⟩

private theorem name_map_write {ev : env.Environment} {snaps : List env.Environment}
    {m m' : storage.Map (alloc.sync.Arc Str) U32} {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    {display : alloc.sync.Arc Str} {n : U32}
    (hj : EnvJournaled ev snaps) (borrow : env.Environment.name_map_mut ev = .ok (m, back))
    (ins : storage.Map.insert (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord m display n = .ok m') : EnvJournaled (back m') snaps := by
  obtain ⟨hm, hb⟩ := name_map_mut_eq borrow
  obtain ⟨hmap, hnames, hkeys, hint⟩ := hb m'
  apply hj.names_write (name_map_mut_decls borrow m') hint (by simp [NamesPrefix, hnames, hkeys])
  rw [hm] at ins
  rw [hmap]
  exact fun j => journaled_insert _ _ _ _ lawfulKey_arcStr j ins

private theorem journaled_insert_if_absent {K V : Type} [DecidableEq K] {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {SH : storage.StableHash K} {C : core.clone.Clone K} {P : storage.PageRecord (K × V)}
    {m m' : storage.Map K V} {key : K} {value : V} {inserted : Bool} {snaps}
    (lawful : LawfulKey E C) (hj : Journaled m snaps)
    (h : storage.Map.insert_if_absent H E SH C P m key value = .ok (inserted, m')) :
    Journaled m' snaps ∧ m'.flat = m.flat := by
  unfold storage.Map.insert_if_absent at h
  obtain ⟨step, stepRun, h⟩ := bind_eq_ok h
  cases step with
  | inl _ =>
    peel h as ⟨present, _ignored⟩
    by_cases found : present = true
    · simp only [found] at h
      cases Result.ok_injective h
      exact ⟨hj, rfl⟩
    · simp only [found] at h
      obtain ⟨m2, insertRun, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact journaled_insert _ _ _ _ lawful hj insertRun
  | inr out =>
    obtain ⟨b, m2⟩ := out
    cases Result.ok_injective h
    cases flat : m.flat with
    | some fl =>
      simp only [flat, core.option.Option.is_none] at stepRun
      cases Result.ok_injective stepRun
    | none =>
      cases undo : m.undo with
      | some frame =>
        simp only [flat, undo, core.option.Option.is_none] at stepRun
        cases Result.ok_injective stepRun
      | none =>
        simp only [flat, undo, core.option.Option.is_none] at stepRun
        obtain ⟨⟨slot, back⟩, _, stepRun⟩ := bind_eq_ok stepRun
        cases slot
        · cases Result.ok_injective stepRun
          exact ⟨(journaled_none (by rfl)).mpr ((journaled_none undo).mp hj), rfl⟩
        · obtain ⟨⟨_, _⟩, _, stepRun⟩ := bind_eq_ok stepRun
          cases Result.ok_injective stepRun
          exact ⟨(journaled_none (by rfl)).mpr ((journaled_none undo).mp hj), rfl⟩

private theorem record_new_name_journaled {ev ev' : env.Environment} {n n' : U32}
    {key : env.NameKey} {display : alloc.sync.Arc Str} {track : Bool} {snaps : List env.Environment}
    (hj : EnvJournaled ev snaps) (hwN : ArenaWF ev.names) (hwK : ArenaWF ev.name_keys)
    (h : env.Environment.record_new_name ev n key display track = .ok (n', ev')) :
    EnvJournaled ev' snaps := by
  unfold env.Environment.record_new_name at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨keys, pushedKey, h⟩ := bind_eq_ok h
  have subKey := arena_push_prefix hwK pushedKey
  have grow {names : verified_arena.Arena (alloc.sync.Arc Str)} {shown : alloc.sync.Arc Str}
      (pushed : verified_arena.Arena.push ev.names shown = .ok names) :
      EnvJournaled { ev with names := names, name_keys := keys, checking_cache := none } snaps :=
    hj.names_write rfl rfl ⟨arena_push_prefix hwN pushed, subKey⟩ (fun j => ⟨j, rfl⟩)
  obtain ⟨step, branch, h⟩ := bind_eq_ok h
  cases step with
  | inr p =>
    cases track with
    | true => cases Result.ok_injective branch
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at branch
      obtain ⟨tracked, _, branch⟩ := bind_eq_ok branch
      cases tracked with
      | true => cases Result.ok_injective branch
      | false =>
        obtain ⟨names, pushed, branch⟩ := bind_eq_ok branch
        cases Sum.inr.inj (Result.ok_injective branch)
        cases Result.ok_injective h
        exact grow pushed
  | inl _ =>
    obtain ⟨names, pushed, h⟩ := bind_eq_ok h
    have kept := grow pushed
    obtain ⟨held, _, h⟩ := bind_eq_ok h
    cases held with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨found, _, h⟩ := bind_eq_ok h
      cases found with
      | true =>
        cases Result.ok_injective h
        exact kept
      | false =>
        obtain ⟨⟨m, back⟩, borrow, h⟩ := bind_eq_ok h
        obtain ⟨m', inserted, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact name_map_write kept borrow inserted
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨opened, back⟩, get, h⟩ := bind_eq_ok h
      cases opened with
      | none =>
        rcases arcGetMutLaw _ _ _ get with ⟨_, eq⟩ | ⟨bad, _⟩
        · peel h as ⟨found, _foundRun⟩
          rw [eq] at h
          cases found with
          | true =>
            cases Result.ok_injective h
            exact kept
          | false =>
            obtain ⟨⟨m, back⟩, borrow, h⟩ := bind_eq_ok h
            obtain ⟨m', inserted, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            exact name_map_write kept borrow inserted
        · cases bad
      | some m =>
        rcases arcGetMutLaw _ _ _ get with ⟨bad, _⟩ | ⟨eq, restore⟩
        · cases bad
        · cases Option.some.inj eq
          obtain ⟨⟨inserted, m'⟩, ins, h⟩ := bind_eq_ok h
          simp only [restore] at h
          cases inserted with
          | false =>
            cases Result.ok_injective h
            exact kept.names_write rfl rfl (by exact ⟨List.prefix_rfl, List.prefix_rfl⟩)
              (fun j => journaled_insert_if_absent lawfulKey_arcStr j ins)
          | true =>
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            exact kept.names_write rfl rfl (by exact ⟨List.prefix_rfl, List.prefix_rfl⟩)
              (fun j => journaled_insert_if_absent lawfulKey_arcStr j ins)

/-- `Environment::intern_name_in` (`env.rs:450-493`) keeps the environments at the open checkpoints: it
fills the interner through its entry and appends to the name arenas and the name map. -/
theorem intern_name_journaled {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (hwN : ArenaWF ev.names) (hwK : ArenaWF ev.name_keys)
    {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) : EnvJournaled ev' snaps := by
  obtain ⟨hjd, hfd, hjm, hfm, hji, hfi, hpw⟩ := hj
  have changeIntern {m : storage.Map env.NameKey U32}
      (kept : Journaled m (snaps.map fun e => mapSnap e.name_intern) ∧ m.flat = ev.name_intern.flat) :
      EnvJournaled { ev with name_intern := m } snaps :=
    ⟨hjd, hfd, hjm, hfm, kept.1, fun e he => (hfi e he).trans kept.2.symm,
      pairwise_snoc_extend hpw ⟨List.prefix_rfl, List.prefix_rfl⟩⟩
  unfold env.Environment.intern_name_in at h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨entry, back⟩, entryRun, h⟩ := bind_eq_ok h
  obtain ⟨occupied, vacant⟩ := map_entry_journaled _ _ _ _ _ lawfulKey_nameKey hji entryRun
  cases entry with
  | Occupied found =>
    cases Result.ok_injective h
    exact changeIntern (occupied _ _ rfl)
  | Vacant empty =>
    obtain ⟨⟨⟨k, slot⟩, writeBack⟩, keyRun, h⟩ := bind_eq_ok h
    obtain ⟨without, inserted⟩ := vacant empty k slot writeBack rfl keyRun
    cases k <;> dsimp only at h
    case Root =>
      unwind h
      cases Result.ok_injective h
      exact changeIntern without
    all_goals
      peel h as ⟨pretty, _prettyRun⟩
      obtain ⟨_, _⟩ := pretty
      peel h as ⟨guard, _guardRun⟩
      peel h as ⟨slot', add⟩
      peel h as ⟨updated, recordRun⟩
      obtain ⟨_, _⟩ := updated
      cases Result.ok_injective h
      exact record_new_name_journaled (changeIntern (inserted _ slot' add)) hwN hwK recordRun

private theorem compact_str_journaled (part : Str)
    (back : Option env.CompactNameIntern → Option env.CompactNameIntern) :
    ∀ decls names nameMap keys nameIntern cache declsLedger namesLedger label undo written
      pre buf track compact hash mask idx tail (out : U32 × env.Environment × String) (snaps : List env.Environment),
      env.Environment.str_name_in_loop part back decls names nameMap keys nameIntern cache
        declsLedger namesLedger label undo written pre buf track compact hash mask idx tail = .ok out →
      ArenaWF names → ArenaWF keys →
      EnvJournaled ⟨decls, names, nameMap, keys, nameIntern, some compact, cache, declsLedger,
        namesLedger, label, undo, written⟩ snaps → EnvJournaled out.2.1 snaps := by
  partial_induct env.Environment.str_name_in_loop
  intro loop ih decls names nameMap keys nameIntern cache declsLedger namesLedger label undo written
    pre buf track compact hash mask idx tail out snaps h hwN hwK hj
  obtain ⟨n, res, buf'⟩ := out
  change EnvJournaled res snaps
  unwind h
  all_goals
    first
    | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hwN hwK hj
    | (obtain ⟨_, pair⟩ := Prod.mk.inj (Result.ok_injective h)
       obtain ⟨e, _⟩ := Prod.mk.inj pair
       rw [← e]
       refine record_new_name_journaled ?_ hwN hwK (by assumption)
       exact hj.congr rfl rfl rfl rfl rfl)
    | (cases Result.ok_injective h; exact hj.congr rfl rfl rfl rfl rfl)

private theorem compact_num_journaled
    (back : Option env.CompactNameIntern → Option env.CompactNameIntern) :
    ∀ decls names nameMap keys nameIntern cache declsLedger namesLedger label undo written
      pre num buf track compact hash mask idx tail (out : U32 × env.Environment × String) (snaps : List env.Environment),
      env.Environment.num_name_in_loop back decls names nameMap keys nameIntern cache
        declsLedger namesLedger label undo written pre num buf track compact hash mask idx tail = .ok out →
      ArenaWF names → ArenaWF keys →
      EnvJournaled ⟨decls, names, nameMap, keys, nameIntern, some compact, cache, declsLedger,
        namesLedger, label, undo, written⟩ snaps → EnvJournaled out.2.1 snaps := by
  partial_induct env.Environment.num_name_in_loop
  intro loop ih decls names nameMap keys nameIntern cache declsLedger namesLedger label undo written
    pre num buf track compact hash mask idx tail out snaps h hwN hwK hj
  obtain ⟨n, res, buf'⟩ := out
  change EnvJournaled res snaps
  unwind h
  all_goals
    first
    | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hwN hwK hj
    | (obtain ⟨_, pair⟩ := Prod.mk.inj (Result.ok_injective h)
       obtain ⟨e, _⟩ := Prod.mk.inj pair
       rw [← e]
       refine record_new_name_journaled ?_ hwN hwK (by assumption)
       exact hj.congr rfl rfl rfl rfl rfl)
    | (cases Result.ok_injective h; exact hj.congr rfl rfl rfl rfl rfl)

theorem str_name_journaled {ev ev' : env.Environment} {pre n : U32} {part : Str}
    {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (hwN : ArenaWF ev.names) (hwK : ArenaWF ev.name_keys)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) : EnvJournaled ev' snaps := by
  unfold env.Environment.str_name at h
  obtain ⟨buf, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.str_name_in at run
  cases ci : ev.compact_name_intern with
  | none =>
    simp only [ci, core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair] at run
    peel run as ⟨arc, _arcRun⟩
    refine intern_name_journaled (ev := { ev with compact_name_intern := none }) ?_ hwN hwK run
    exact hj.congr rfl rfl rfl rfl rfl
  | some compact =>
    simp only [ci, core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair, lift] at run
    peel run as ⟨hash, _hashRun⟩
    peel run as ⟨tail, _tailRun⟩
    exact compact_str_journaled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ snaps run hwN hwK
      (hj.congr rfl rfl rfl rfl rfl)

theorem num_name_journaled {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (hwN : ArenaWF ev.names) (hwK : ArenaWF ev.name_keys)
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) : EnvJournaled ev' snaps := by
  unfold env.Environment.num_name at h
  obtain ⟨buf, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.num_name_in at run
  cases ci : ev.compact_name_intern with
  | none =>
    simp only [ci, core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair] at run
    refine intern_name_journaled (ev := { ev with compact_name_intern := none }) ?_ hwN hwK run
    exact hj.congr rfl rfl rfl rfl rfl
  | some compact =>
    simp only [ci, core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair, lift] at run
    peel run as ⟨hash, _hashRun⟩
    peel run as ⟨tail, _tailRun⟩
    exact compact_num_journaled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ snaps run hwN hwK
      (hj.congr rfl rfl rfl rfl rfl)


/-! ### The declaration paths' other writers -/

/-- Writing the declaration map through `Environment::decls_mut` with a step that keeps its journal and
flat base keeps the environment's journal. -/
theorem EnvJournaled.decls_write {ev : env.Environment} {snaps : List env.Environment}
    {m1 m2 : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment} (hj : EnvJournaled ev snaps)
    (hdm : env.Environment.decls_mut ev = Result.ok (m1, back))
    (hw : Journaled m1 (snaps.map fun e => mapSnap e.decls) →
      Journaled m2 (snaps.map fun e => mapSnap e.decls) ∧ m2.flat = m1.flat) :
    EnvJournaled (back m2) snaps := by
  obtain ⟨hm1, hdecls, -, hnames, hmap, hkeys, hint⟩ := decls_mut_back hdm m2
  subst hm1
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  obtain ⟨hjd', hfd'⟩ := hw hjd
  unfold EnvJournaled
  rw [hdecls, hmap, hint]
  exact ⟨hjd', fun e he => (hfd e he).trans hfd'.symm, hjn, hfn, hji, hfi,
    pairwise_snoc_replace hpw (by rw [hnames]) (by rw [hkeys])⟩

private theorem env_put_journaled {ev ev' : env.Environment} {d : alloc.sync.Arc env.Decl} {snaps}
    (hj : EnvJournaled ev snaps) (put : env.Environment.put ev d = Result.ok ev') : EnvJournaled ev' snaps := by
  unfold env.Environment.put at put
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at put
  split at put
  · obtain ⟨⟨m, back⟩, mutRun, put⟩ := bind_eq_ok put
    obtain ⟨m', inserted, put⟩ := bind_eq_ok put
    cases Result.ok_injective put
    exact hj.decls_write mutRun (fun journal => journaled_insert _ _ _ _ lawfulKey_u32 journal inserted)
  · obtain ⟨written, _, put⟩ := bind_eq_ok put
    obtain ⟨⟨m, back⟩, mutRun, put⟩ := bind_eq_ok put
    obtain ⟨m', inserted, put⟩ := bind_eq_ok put
    cases Result.ok_injective put
    have kept := hj.congr (ev' := { ev with written := some written }) rfl rfl rfl rfl rfl
    exact kept.decls_write mutRun (fun journal => journaled_insert _ _ _ _ lawfulKey_u32 journal inserted)

/-- `Environment::insert` (`env.rs:629-645`) keeps the environments at the open checkpoints. -/
theorem env_insert_journaled {ev ev' : env.Environment} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {snaps : List env.Environment}
    (hj : EnvJournaled ev snaps) (hi : env.Environment.insert ev d = Result.ok (r, ev')) :
    EnvJournaled ev' snaps := by
  unfold env.Environment.insert at hi
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hi
  unfold env.Environment.insert_arc at hi
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at hi
  by_cases anon : d.name = 0#u32
  · simp only [anon, ↓reduceIte] at hi
    obtain ⟨_, _, hi⟩ := bind_eq_ok hi
    cases Result.ok_injective hi
    exact hj
  simp only [anon, ↓reduceIte] at hi
  obtain ⟨b, _, hi⟩ := bind_eq_ok hi
  obtain ⟨step, stepRun, hi⟩ := bind_eq_ok hi
  have kept : EnvJournaled (match step with | .inl out => out | .inr out => out.2) snaps := by
    by_cases held : b = true
    · simp only [held, ↓reduceIte] at stepRun
      cases Result.ok_injective stepRun
      exact hj
    · simp only [held] at stepRun
      obtain ⟨path, choosePath, stepRun⟩ := bind_eq_ok stepRun
      have pathKept : EnvJournaled (match path with | .inl m => { ev with decls := m } | .inr out => out.2) snaps := by
        by_cases noWrites : core.option.Option.is_none ev.written = true
        · simp only [noWrites, ↓reduceIte] at choosePath
          obtain ⟨⟨o, back⟩, getMut, choosePath⟩ := bind_eq_ok choosePath
          rcases arcGetMutLaw ev.decls o back getMut with ⟨rfl, restore⟩ | ⟨rfl, restore⟩
          · cases Result.ok_injective choosePath
            exact hj.congr restore rfl rfl rfl rfl
          · obtain ⟨⟨inserted, m⟩, insertRun, choosePath⟩ := bind_eq_ok choosePath
            have h := journaled_insert_if_absent lawfulKey_u32 hj.1 insertRun
            have journal : EnvJournaled { ev with decls := back (some m) } snaps := by
              obtain ⟨_, flat, names, nameFlat, intern, internFlat, chain⟩ := hj
              refine ⟨?_, ?_, names, nameFlat, intern, internFlat, ?_⟩
              · rw [show ({ ev with decls := back (some m) } : env.Environment).decls = m from restore m]
                exact h.1
              · intro snap mem
                change snap.decls.flat = (back (some m)).flat
                rw [restore, h.2]
                exact flat snap mem
              · exact pairwise_snoc_replace chain rfl rfl
            unwind choosePath
            all_goals
              cases Result.ok_injective choosePath
              exact journal.congr rfl rfl rfl rfl rfl
        · simp only [noWrites] at choosePath
          cases Result.ok_injective choosePath
          exact hj
      cases path <;> (cases Result.ok_injective stepRun; exact pathKept)
  cases step with
  | inr out =>
    obtain ⟨_, _⟩ := out
    cases Result.ok_injective hi
    exact kept
  | inl out =>
    simp only at hi
    obtain ⟨present, _, hi⟩ := bind_eq_ok hi
    cases present
    · simp only [Bool.false_eq_true, ↓reduceIte] at hi
      obtain ⟨ev2, put, hi⟩ := bind_eq_ok hi
      cases Result.ok_injective hi
      exact env_put_journaled (kept.congr rfl rfl rfl rfl rfl) put
    · simp only [↓reduceIte] at hi
      unwind hi
      cases Result.ok_injective hi
      exact kept

/-- `inductive::replace` keeps the environment's journal. -/
theorem inductive_replace_journaled {inp out : parse.Input} {d : env.Decl} {snaps : List env.Environment}
    (hj : EnvJournaled inp.env snaps) (h : inductive.replace inp d = Result.ok out) : EnvJournaled out.env snaps := by
  unfold inductive.replace at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨ev, put, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact env_put_journaled hj put












/-- Releasing the sole reference to a ledger holder removes its entry. -/
theorem mapLedger_release_singleton {ledger ledger' : env.MapLedger} {label : U64}
    (holders : ledger.holders.val = [(label, 1#usize)])
    (call : env.MapLedger.release ledger label = Result.ok ledger') : ledger'.holders.val = [] := by
  let inst := core.slice.index.SliceIndexUsizeSlice (U64 × Usize)
  have readEq : Slice.index_usize ledger.holders.slice 0#usize = Result.ok (label, 1#usize) := by
    have sliceVal : ledger.holders.slice.val = [(label, 1#usize)] := holders
    simp [Slice.index_usize, sliceVal]
  have lenEq : alloc.vec.Vec.len ledger.holders = 1#usize := by
    apply UScalar.eq_of_val_eq
    simp [alloc.vec.Vec.len, holders]
  have entryEq : env.MapLedger.entry ledger label = Result.ok (some 0#usize) := by
    change Kernel.env.MapLedger.entry_loop ledger label 0#usize = _
    rw [Kernel.env.MapLedger.entry_loop.eq_def, lenEq]
    rw [ite_eq_left (show 0#usize < 1#usize by decide)]
    change Std.bind (Slice.index_usize ledger.holders.slice 0#usize) _ = _
    rw [readEq, bind_ok]
    simp
  let write (p : U64 × Usize) : alloc.vec.Vec (U64 × Usize) :=
    { slice := Slice.set ledger.holders.slice 0#usize p }
  have mutEq : alloc.vec.Vec.index_mut inst ledger.holders 0#usize = Result.ok ((label, 1#usize), write) := by
    unfold alloc.vec.Vec.index_mut
    change Std.bind (Slice.index_mut_usize ledger.holders.slice 0#usize) _ = _
    unfold Slice.index_mut_usize
    simp only [readEq, bind_tc_ok, bind_ok]
    rfl
  have subEq : lift (Usize.wrapping_sub 1#usize 1#usize) = Result.ok 0#usize := by
    change Result.ok ((1#usize).wrapping_sub 1#usize) = _
    congr 1
    apply UScalar.eq_of_val_eq
    simp [UScalar.wrapping_sub_val_eq]
    have sizePositive : 0 < Usize.size := by
      rw [Usize.size]
      exact Nat.pow_pos (by decide)
    rw [show 1 + (Usize.size - 1) = Usize.size by omega, Nat.mod_self]
  let updated := write (label, 0#usize)
  have updatedVal : updated.val = [(label, 0#usize)] := by
    change (Slice.set ledger.holders.slice 0#usize (label, 0#usize)).val = _
    have sliceVal : ledger.holders.slice.val = [(label, 1#usize)] := holders
    simp [Slice.set, Slice.setAtNat, sliceVal]
  have checkEq : alloc.vec.Vec.index inst updated 0#usize = Result.ok (label, 0#usize) := by
    change Slice.index_usize updated.slice 0#usize = _
    have sliceVal : updated.slice.val = [(label, 0#usize)] := updatedVal
    simp [Slice.index_usize, sliceVal]
  unfold env.MapLedger.release at call
  simp only [entryEq, core.option.Option.expect, ofOption, bind_ok] at call
  change Std.bind (alloc.vec.Vec.index_mut inst ledger.holders 0#usize) _ = _ at call
  rw [mutEq, bind_ok] at call
  change Std.bind (lift (Usize.wrapping_sub 1#usize 1#usize)) _ = _ at call
  rw [subEq, bind_ok] at call
  change Std.bind (alloc.vec.Vec.index inst updated 0#usize) _ = _ at call
  rw [checkEq, bind_ok] at call
  change (if 0#usize = 0#usize then _ else _) = _ at call
  rw [ite_eq_left rfl] at call
  obtain ⟨⟨_, remaining⟩, removed, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  cases Result.ok_injective finish
  change remaining.val = []
  let singleton := alloc.vec.Vec.from [(label, 0#usize)] (by
    rw [← updatedVal]
    exact updated.property)
  have updatedEq := alloc.vec.Vec.ext updated singleton updatedVal
  change alloc.vec.Vec.swap_remove alloc.alloc.Global updated 0#usize = _ at removed
  rw [updatedEq] at removed
  unfold alloc.vec.Vec.swap_remove at removed
  simp [singleton, alloc.vec.Vec.from] at removed
  cases Result.ok_injective removed
  rfl

/-- Holding and then releasing a ledger with at most one existing holder restores its exact holders and label. -/
theorem mapLedger_hold_release_small {ledger held mid ledger' : env.MapLedger} {label : U64}
    (hsmall : ledger.holders.val = [] ∨ ∃ l0, ledger.holders.val = [(l0, 1#usize)])
    (hhold : env.MapLedger.hold ledger = Result.ok (label, held))
    (hmid : mid.holders = held.holders)
    (hrel : env.MapLedger.release { mid with label := label } label = Result.ok ledger') :
    ledger'.holders.val = ledger.holders.val ∧ ledger'.label = ledger.label := by
  let inst := core.slice.index.SliceIndexUsizeSlice (U64 × Usize)
  have h1sub1 : lift (Usize.wrapping_sub 1#usize 1#usize) = Result.ok 0#usize := by
    change Result.ok ((1#usize).wrapping_sub 1#usize) = _
    congr 1; apply UScalar.eq_of_val_eq
    simp [UScalar.wrapping_sub_val_eq]
    have sizePositive : 0 < Usize.size := by rw [Usize.size]; exact Nat.pow_pos (by decide)
    rw [show 1 + (Usize.size - 1) = Usize.size by omega, Nat.mod_self]
  have h2sub1 : lift (Usize.wrapping_sub 2#usize 1#usize) = Result.ok 1#usize := by
    change Result.ok ((2#usize).wrapping_sub 1#usize) = _
    congr 1; apply UScalar.eq_of_val_eq
    simp [UScalar.wrapping_sub_val_eq]
    have sizePositive : 1 < Usize.size := by
      rw [Usize.size]
      rcases System.Platform.numBits_eq with hb | hb <;> simp [Usize.numBits, UScalarTy.numBits, hb]
    rw [show 2 + (Usize.size - 1) = 1 + Usize.size by omega, Nat.add_mod_right, Nat.mod_eq_of_lt sizePositive]
  rcases hsmall with hempty | ⟨l0, hsing⟩
  · -- Empty ledger: hold pushes (ledger.label, 1), release removes it.
    have lenEq : alloc.vec.Vec.len ledger.holders = 0#usize := by
      apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, hempty]
    have entry0 : env.MapLedger.entry ledger ledger.label = Result.ok none := by
      change env.MapLedger.entry_loop ledger ledger.label 0#usize = _
      rw [env.MapLedger.entry_loop.eq_def, lenEq]
      simp
    unfold env.MapLedger.hold at hhold
    rw [entry0, bind_ok] at hhold
    obtain ⟨v1, hv1, hhold⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hhold
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hhold)
    have hv1Val : v1.val = [(ledger.label, 1#usize)] := by
      unfold alloc.vec.Vec.push at hv1; dsimp only at hv1
      split at hv1
      · cases Result.ok_injective hv1; simp [hempty]
      · simp at hv1
    have hrel' := mapLedger_release_singleton (ledger := { mid with label := ledger.label })
      (by dsimp only; rw [hmid]; exact hv1Val) hrel
    have hlbl : ledger'.label = ledger.label := by
      unfold env.MapLedger.release at hrel
      iterate 4 obtain ⟨_, _, hrel⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrel
      dsimp only at hrel
      obtain ⟨⟨_, i4⟩, _, hrel⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrel
      simp only [Aeneas.Std.uncurry_apply_pair] at hrel
      split at hrel
      · obtain ⟨_, _, hrel⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrel
        cases Result.ok_injective hrel; rfl
      · cases Result.ok_injective hrel; rfl
    exact ⟨hrel'.trans hempty.symm, hlbl⟩
  · -- Singleton ledger [(l0, 1#usize)]
    have read0 : Slice.index_usize ledger.holders.slice 0#usize = Result.ok (l0, 1#usize) := by
      have sv : ledger.holders.slice.val = [(l0, 1#usize)] := hsing
      simp [Slice.index_usize, sv]
    have len1 : alloc.vec.Vec.len ledger.holders = 1#usize := by
      apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, hsing]
    by_cases hsame : l0 = ledger.label
    · have hsame' : ledger.label = l0 := hsame.symm
      have entry0 : env.MapLedger.entry ledger l0 = Result.ok (some 0#usize) := by
        change env.MapLedger.entry_loop ledger l0 0#usize = _
        rw [env.MapLedger.entry_loop.eq_def, len1, ite_eq_left (show 0#usize < 1#usize by decide)]
        change Std.bind (Slice.index_usize ledger.holders.slice 0#usize) _ = _
        rw [read0, bind_ok]; simp
      unfold env.MapLedger.hold at hhold
      rw [hsame'] at hhold ⊢
      rw [entry0, bind_ok] at hhold
      have idx0 : alloc.vec.Vec.index inst ledger.holders 0#usize = Result.ok (l0, 1#usize) := read0
      change Std.bind (alloc.vec.Vec.index inst ledger.holders 0#usize) _ = _ at hhold
      rw [idx0, bind_ok] at hhold
      obtain ⟨o1, ho1, hhold⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hhold
      obtain ⟨i2, hi2, hhold⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hhold
      have hi2Eq : i2 = 2#usize := by
        unfold core.option.Option.expect at hi2
        cases o1 with
        | none => simp at hi2
        | some v =>
          cases Result.ok_injective hi2
          have h := Result.ok_injective ho1
          have hsp := core.num.checked_add_UScalar_bv_spec 1#usize 1#usize
          rw [show core.num.checked_add_UScalar 1#usize 1#usize = some i2 from h] at hsp
          exact UScalar.eq_of_val_eq hsp.2.1
      subst hi2Eq
      let write (p : U64 × Usize) : alloc.vec.Vec (U64 × Usize) :=
        { slice := Slice.set ledger.holders.slice 0#usize p }
      have mutEq : alloc.vec.Vec.index_mut inst ledger.holders 0#usize = Result.ok ((l0, 1#usize), write) := by
        unfold alloc.vec.Vec.index_mut
        change Std.bind (Slice.index_mut_usize ledger.holders.slice 0#usize) _ = _
        unfold Slice.index_mut_usize
        simp only [read0, bind_tc_ok, bind_ok]; rfl
      change Std.bind (alloc.vec.Vec.index_mut inst ledger.holders 0#usize) _ = _ at hhold
      rw [mutEq, bind_ok] at hhold
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hhold)
      have hmidVal : mid.holders.val = [(l0, 2#usize)] := by
        rw [hmid]; change (Slice.set ledger.holders.slice 0#usize (l0, 2#usize)).val = _
        have sv : ledger.holders.slice.val = [(l0, 1#usize)] := hsing
        simp [Slice.set, Slice.setAtNat, sv]
      have read2 : Slice.index_usize mid.holders.slice 0#usize = Result.ok (l0, 2#usize) := by
        have sv : mid.holders.slice.val = [(l0, 2#usize)] := hmidVal
        simp [Slice.index_usize, sv]
      have lenM : alloc.vec.Vec.len mid.holders = 1#usize := by
        apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, hmidVal]
      have entryM : env.MapLedger.entry { mid with label := l0 } l0 = Result.ok (some 0#usize) := by
        change env.MapLedger.entry_loop { mid with label := l0 } l0 0#usize = _
        rw [env.MapLedger.entry_loop.eq_def, lenM, ite_eq_left (show 0#usize < 1#usize by decide)]
        change Std.bind (Slice.index_usize mid.holders.slice 0#usize) _ = _
        rw [read2, bind_ok]; simp
      let writeM (p : U64 × Usize) : alloc.vec.Vec (U64 × Usize) :=
        { slice := Slice.set mid.holders.slice 0#usize p }
      have mutM : alloc.vec.Vec.index_mut inst mid.holders 0#usize = Result.ok ((l0, 2#usize), writeM) := by
        unfold alloc.vec.Vec.index_mut
        change Std.bind (Slice.index_mut_usize mid.holders.slice 0#usize) _ = _
        unfold Slice.index_mut_usize
        simp only [read2, bind_tc_ok, bind_ok]; rfl
      let upd := writeM (l0, 1#usize)
      have updVal : upd.val = [(l0, 1#usize)] := by
        change (Slice.set mid.holders.slice 0#usize (l0, 1#usize)).val = _
        have sv : mid.holders.slice.val = [(l0, 2#usize)] := hmidVal
        simp [Slice.set, Slice.setAtNat, sv]
      have chkM : alloc.vec.Vec.index inst upd 0#usize = Result.ok (l0, 1#usize) := by
        change Slice.index_usize upd.slice 0#usize = _
        have sv : upd.slice.val = [(l0, 1#usize)] := updVal
        simp [Slice.index_usize, sv]
      unfold env.MapLedger.release at hrel
      simp only [entryM, core.option.Option.expect, ofOption, bind_ok] at hrel
      change Std.bind (alloc.vec.Vec.index_mut inst mid.holders 0#usize) _ = _ at hrel
      rw [mutM, bind_ok] at hrel
      change Std.bind (lift (Usize.wrapping_sub 2#usize 1#usize)) _ = _ at hrel
      rw [h2sub1, bind_ok] at hrel
      change Std.bind (alloc.vec.Vec.index inst upd 0#usize) _ = _ at hrel
      rw [chkM, bind_ok] at hrel
      change (if 1#usize = 0#usize then _ else _) = _ at hrel
      rw [ite_eq_right (by decide)] at hrel
      cases Result.ok_injective hrel
      exact ⟨updVal.trans hsing.symm, rfl⟩
    · -- l0 ≠ ledger.label: hold pushes (ledger.label, 1) at index 1, release swap_removes index 1.
      have h0add1 : lift (Usize.wrapping_add 0#usize 1#usize) = Result.ok 1#usize := by
        change Result.ok ((0#usize).wrapping_add 1#usize) = _
        congr 1; apply UScalar.eq_of_val_eq
        have h1lt : 1 < UScalar.size UScalarTy.Usize := by
          rw [UScalar.size]
          rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalarTy.numBits, hb]
        rw [UScalar.wrapping_add_val_eq]
        change (0 + 1) % UScalar.size UScalarTy.Usize = 1
        exact Nat.mod_eq_of_lt h1lt
      have entry0 : env.MapLedger.entry ledger ledger.label = Result.ok none := by
        change env.MapLedger.entry_loop ledger ledger.label 0#usize = _
        rw [env.MapLedger.entry_loop.eq_def, len1, ite_eq_left (show 0#usize < 1#usize by decide)]
        change Std.bind (Slice.index_usize ledger.holders.slice 0#usize) _ = _
        rw [read0, bind_ok]
        change (if l0 = ledger.label then _ else _) = _
        rw [ite_eq_right hsame, h0add1, bind_ok]
        rw [env.MapLedger.entry_loop.eq_def, len1, ite_eq_right (by decide)]
      unfold env.MapLedger.hold at hhold
      rw [entry0, bind_ok] at hhold
      obtain ⟨v1, hv1, hhold⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hhold
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hhold)
      have hmidVal : mid.holders.val = [(l0, 1#usize), (ledger.label, 1#usize)] := by
        rw [hmid]
        unfold alloc.vec.Vec.push at hv1; dsimp only at hv1
        split at hv1
        · cases Result.ok_injective hv1; simp [hsing]
        · simp at hv1
      have lenM : alloc.vec.Vec.len mid.holders = 2#usize := by
        apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, hmidVal]
      have readM0 : Slice.index_usize mid.holders.slice 0#usize = Result.ok (l0, 1#usize) := by
        have sv : mid.holders.slice.val = [(l0, 1#usize), (ledger.label, 1#usize)] := hmidVal
        simp [Slice.index_usize, sv]
      have readM1 : Slice.index_usize mid.holders.slice 1#usize = Result.ok (ledger.label, 1#usize) := by
        have sv : mid.holders.slice.val = [(l0, 1#usize), (ledger.label, 1#usize)] := hmidVal
        simp [Slice.index_usize, sv]
      have entryM : env.MapLedger.entry { mid with label := ledger.label } ledger.label = Result.ok (some 1#usize) := by
        change env.MapLedger.entry_loop { mid with label := ledger.label } ledger.label 0#usize = _
        rw [env.MapLedger.entry_loop.eq_def, lenM, ite_eq_left (show 0#usize < 2#usize by decide)]
        change Std.bind (Slice.index_usize mid.holders.slice 0#usize) _ = _
        rw [readM0, bind_ok]
        change (if l0 = ledger.label then _ else _) = _
        rw [ite_eq_right hsame, h0add1, bind_ok]
        rw [env.MapLedger.entry_loop.eq_def, lenM, ite_eq_left (show 1#usize < 2#usize by decide)]
        change Std.bind (Slice.index_usize mid.holders.slice 1#usize) _ = _
        rw [readM1, bind_ok]; simp
      let writeM (p : U64 × Usize) : alloc.vec.Vec (U64 × Usize) :=
        { slice := Slice.set mid.holders.slice 1#usize p }
      have mutM : alloc.vec.Vec.index_mut inst mid.holders 1#usize = Result.ok ((ledger.label, 1#usize), writeM) := by
        unfold alloc.vec.Vec.index_mut
        change Std.bind (Slice.index_mut_usize mid.holders.slice 1#usize) _ = _
        unfold Slice.index_mut_usize
        simp only [readM1, bind_tc_ok, bind_ok]; rfl
      let upd := writeM (ledger.label, 0#usize)
      have updVal : upd.val = [(l0, 1#usize), (ledger.label, 0#usize)] := by
        change (Slice.set mid.holders.slice 1#usize (ledger.label, 0#usize)).val = _
        have sv : mid.holders.slice.val = [(l0, 1#usize), (ledger.label, 1#usize)] := hmidVal
        simp [Slice.set, Slice.setAtNat, sv]
      have chkM : alloc.vec.Vec.index inst upd 1#usize = Result.ok (ledger.label, 0#usize) := by
        change Slice.index_usize upd.slice 1#usize = _
        have sv : upd.slice.val = [(l0, 1#usize), (ledger.label, 0#usize)] := updVal
        simp [Slice.index_usize, sv]
      unfold env.MapLedger.release at hrel
      simp only [entryM, core.option.Option.expect, ofOption, bind_ok] at hrel
      change Std.bind (alloc.vec.Vec.index_mut inst mid.holders 1#usize) _ = _ at hrel
      rw [mutM, bind_ok] at hrel
      change Std.bind (lift (Usize.wrapping_sub 1#usize 1#usize)) _ = _ at hrel
      rw [h1sub1, bind_ok] at hrel
      change Std.bind (alloc.vec.Vec.index inst upd 1#usize) _ = _ at hrel
      rw [chkM, bind_ok] at hrel
      change (if 0#usize = 0#usize then _ else _) = _ at hrel
      rw [ite_eq_left rfl] at hrel
      obtain ⟨⟨_, remaining⟩, removed, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrel
      cases Result.ok_injective finish
      let pair := alloc.vec.Vec.from [(l0, 1#usize), (ledger.label, 0#usize)] (by
        rw [← updVal]; exact upd.property)
      have updEq := alloc.vec.Vec.ext upd pair updVal
      change alloc.vec.Vec.swap_remove alloc.alloc.Global upd 1#usize = _ at removed
      rw [updEq] at removed
      unfold alloc.vec.Vec.swap_remove at removed
      simp [pair, alloc.vec.Vec.from] at removed
      cases Result.ok_injective removed
      exact ⟨hsing.symm, rfl⟩

end Layered.Check
