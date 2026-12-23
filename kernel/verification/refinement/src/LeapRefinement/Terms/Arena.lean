module

public import Kernel
public import Metalean.Level.Quot.Order
public import LeapRefinement.Decode
public import LeapRefinement.Fixpoint
public import LeapRefinement.Models.Host

/-!
# In-Memory Arenas, Freeze/Fork Preservation, and Name/Universe/Term Arena Decoding

Pin-independent foundational library over the shared decoding definitions in
`LeapRefinement.Decode` (`Leap.EndStatement.{arenaLen, arenaCell, strToUTF8?, NameKeyDenotes,
UniverseArgs.toList, RawUnivDenotes, UnivDenotes}`):
- `verified_arena.Arena`: `InMemoryArenaWF`, `ArenaExtends`, bridge `arenaCell_eq_append`
  connecting the reviewed `try_get`-routed `arenaCell` to in-memory list concatenation, and
  exact specifications of `try_get`, `get`, `len`, `push`, `freeze` (under `Arc.get_mut` law),
  and `fork`.
- `NameKeyDenotes.{functional, mono}` for the shared `Leap.EndStatement.NameKeyDenotes`.
- `SafeScopedUniv`, `RawUnivDenotes.{functional, mono}`, `UnivDenotes.{functional, mono}` for
  the shared `Leap.EndStatement.{RawUnivDenotes, UnivDenotes}`.
- `RawTerm` and `RawTermDenotes` (syntactic intermediate AST for de Bruijn shifting/substitution),
  plus functionality and monotonicity under cell extension.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Error Metalean
open Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Leap.Refinement.Terms

/-! ### Core arena well-formedness and extension -/

/-- Well-formedness of an in-memory `verified_arena.Arena`: no packed flat base, stored base
length equals `values.val.length`, and the combined extent fits in `usize`. -/
structure InMemoryArenaWF {α : Type} (a : verified_arena.Arena α) : Prop where
  unpacked : a.base.flat = none
  baseLen : a.base.len.val = a.base.values.val.length
  bounded : arenaLen a ≤ Usize.max

/-- `ArenaExtends a b` states that every occupied cell in `a` retains the exact same value in `b`. -/
def ArenaExtends {α : Type} [ArenaRecord α] (a b : verified_arena.Arena α) : Prop :=
  ∀ i x, arenaCell a i = some x → arenaCell b i = some x

theorem ArenaExtends.refl {α : Type} [ArenaRecord α] (a : verified_arena.Arena α) : ArenaExtends a a :=
  fun _ _ h => h

theorem ArenaExtends.trans {α : Type} [ArenaRecord α] {a b c : verified_arena.Arena α}
    (h₁ : ArenaExtends a b) (h₂ : ArenaExtends b c) : ArenaExtends a c :=
  fun i x h => h₂ i x (h₁ i x h)

private theorem tail_index_no_wrap (i n : Usize) (hi : n.val ≤ i.val) :
    (core.num.Usize.wrapping_sub i n).val = i.val - n.val := by
  rw [core.num.Usize.wrapping_sub_val_eq]
  have hm : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  have hb : i.val ≤ Usize.max := by scalar_tac
  have hn : n.val ≤ Usize.max := by scalar_tac
  rw [show i.val + (UScalar.size .Usize - n.val) =
      (i.val - n.val) + UScalar.size .Usize by omega]
  simp only [Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-! ### Exact specifications of `verified_arena.Arena` operations and `arenaCell` bridge -/

theorem arena_try_get_eq_append {α : Type} (r : storage.PageRecord α) {a : verified_arena.Arena α}
    (i : Usize) (hw : InMemoryArenaWF a) :
    verified_arena.Arena.try_get r a i = ok ((a.base.values.val ++ a.tail.val)[i.val]?) := by
  unfold verified_arena.Arena.try_get storage.Base.get_with_tail
  simp only [alloc.sync.Arc.deref, lift, bind_ok, slice_get_usize_spec, alloc.vec.Vec.deref,
    Slice.from_val]
  by_cases hlt : i.val < a.base.values.val.length
  · rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
  · have hge : a.base.values.val.length ≤ i.val := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge, List.getElem?_eq_none hge, ← hw.baseLen]
    rw [tail_index_no_wrap i a.base.len (by rw [hw.baseLen]; exact hge)]
    cases htail : a.tail.val[i.val - a.base.len.val]? with
    | some v => rfl
    | none =>
      simp only [storage.Base.get_packed, hw.unpacked, core.option.Option.as_ref, bind_ok]

/-- Cell access via the reviewed `try_get`-routed `arenaCell` agrees with
`(a.base.values.val ++ a.tail.val)[i]?` whenever `InMemoryArenaWF a`. -/
theorem arenaCell_eq_append {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (hwf : InMemoryArenaWF a) (i : Nat) :
    arenaCell a i = (a.base.values.val ++ a.tail.val)[i]? := by
  unfold arenaCell
  by_cases hi : i ≤ Usize.max
  · simp only [hi, ↓reduceDIte]
    have htry := arena_try_get_eq_append ArenaRecord.record (Usize.ofNatCore i (by
      have hlt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
        have : 0 < 2 ^ System.Platform.numBits := by positivity
        omega
      omega)) hwf
    have hex : ∃ o : Option α, verified_arena.Arena.try_get ArenaRecord.record a (Usize.ofNatCore i (by
      have hlt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
        have : 0 < 2 ^ System.Platform.numBits := by positivity
        omega
      omega)) = Result.ok o := ⟨_, htry⟩
    simp only [hex, ↓reduceDIte]
    exact Result.ok_injective ((Classical.choose_spec hex).symm.trans htry)
  · simp only [hi, ↓reduceDIte]
    have hge : (a.base.values.val ++ a.tail.val).length ≤ i := by
      have hlen : (a.base.values.val ++ a.tail.val).length = arenaLen a := by
        simp [arenaLen, hwf.baseLen]
      have hb := hwf.bounded
      omega
    exact (List.getElem?_eq_none hge).symm

theorem arenaCell_none_of_ge {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (hwf : InMemoryArenaWF a) {i : Nat} (hge : arenaLen a ≤ i) :
    arenaCell a i = none := by
  rw [arenaCell_eq_append hwf]
  apply List.getElem?_eq_none
  simp only [List.length_append, ← hwf.baseLen]
  exact hge

theorem arenaCell_some_lt {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (hwf : InMemoryArenaWF a) {i : Nat} {x : α} (h : arenaCell a i = some x) :
    i < arenaLen a := by
  rw [arenaCell_eq_append hwf] at h
  have hlt := (List.getElem?_eq_some_iff.mp h).1
  simp only [List.length_append, ← hwf.baseLen] at hlt
  exact hlt

/-- Exact specification of `verified_arena.Arena.try_get` on an in-memory arena. -/
theorem arena_try_get {α : Type} [ArenaRecord α] {r : storage.PageRecord α} {a : verified_arena.Arena α}
    {i : Usize} {out : Option α} (h : verified_arena.Arena.try_get r a i = ok out) (hw : InMemoryArenaWF a) :
    out = arenaCell a i.val := by
  rw [arena_try_get_eq_append r i hw] at h
  rw [arenaCell_eq_append hw]
  exact (Result.ok_injective h).symm

/-- Exact specification of `verified_arena.Arena.get` on an in-memory arena. -/
theorem arena_get {α : Type} [ArenaRecord α] {r : storage.PageRecord α} {a : verified_arena.Arena α}
    {i : Usize} {x : α} (h : verified_arena.Arena.get r a i = ok x) (hw : InMemoryArenaWF a) :
    arenaCell a i.val = some x := by
  unfold verified_arena.Arena.get at h
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have ho' : o = arenaCell a i.val := by
    apply arena_try_get (r := r) _ hw
    unfold verified_arena.Arena.try_get
    simpa [alloc.sync.Arc.deref, lift] using ho
  cases o with
  | none =>
    simp [core.option.Option.expect] at h
  | some v =>
    simp [core.option.Option.expect] at h
    cases h
    exact ho'.symm

/-- The stored base length and tail length add exactly when their sum fits in a machine word. -/
theorem arena_len_of_bounded {α : Type} {a : verified_arena.Arena α} {n : Usize}
    (hb : arenaLen a ≤ Usize.max)
    (h : verified_arena.Arena.len a = ok n) :
    n.val = arenaLen a := by
  unfold verified_arena.Arena.len at h
  simp only [alloc.sync.Arc.deref, lift, bind_ok, storage.Base.impl.len] at h
  cases Result.ok_injective h
  exact usize_wrapping_add_val a.base.len (alloc.vec.Vec.len a.tail) hb

/-- Exact specification of `verified_arena.Arena.len` on an in-memory arena. -/
theorem arena_len_spec {α : Type} {a : verified_arena.Arena α} {n : Usize}
    (hwf : InMemoryArenaWF a)
    (h : verified_arena.Arena.len a = ok n) :
    n.val = arenaLen a :=
  arena_len_of_bounded hwf.bounded h

/-- Exact specification of `verified_arena.Arena.push`: preserves `InMemoryArenaWF`,
extends the arena, increments length by 1, and writes `value` at index `arenaLen a`. -/
theorem arena_push_spec {α : Type} [ArenaRecord α] {a a' : verified_arena.Arena α} {value : α}
    (hwf : InMemoryArenaWF a) (hbound : arenaLen a < Usize.max)
    (h : verified_arena.Arena.push a value = ok a') :
    InMemoryArenaWF a' ∧
    ArenaExtends a a' ∧
    arenaLen a' = arenaLen a + 1 ∧
    arenaCell a' (arenaLen a) = some value ∧
    ∀ i, i ≠ arenaLen a → arenaCell a' i = arenaCell a i := by
  unfold verified_arena.Arena.push at h
  obtain ⟨v, hv, hret⟩ := bind_eq_ok h
  have hval : v.val = a.tail.val ++ [value] := vec_push_val hv
  cases Result.ok_injective hret
  have hlen : arenaLen { a with tail := v } = arenaLen a + 1 := by
    simp [arenaLen, hval]; omega
  have hwf' : InMemoryArenaWF { a with tail := v } := {
    unpacked := hwf.unpacked
    baseLen := hwf.baseLen
    bounded := by omega
  }
  have hcell_other : ∀ i, i ≠ arenaLen a → arenaCell { a with tail := v } i = arenaCell a i := by
    intro i hne
    rw [arenaCell_eq_append hwf', arenaCell_eq_append hwf]
    have hlenAll : (a.base.values.val ++ a.tail.val).length = arenaLen a := by
      simp [arenaLen, hwf.baseLen]
    by_cases hlt : i < (a.base.values.val ++ a.tail.val).length
    · rw [show a.base.values.val ++ v.val = (a.base.values.val ++ a.tail.val) ++ [value] by
        simp [hval, List.append_assoc]]
      rw [List.getElem?_append_left hlt]
    · have hgt : (a.base.values.val ++ a.tail.val).length < i := by omega
      rw [show a.base.values.val ++ v.val = (a.base.values.val ++ a.tail.val) ++ [value] by
        simp [hval, List.append_assoc]]
      have hnone1 : [value][i - (a.base.values.val ++ a.tail.val).length]? = none :=
        List.getElem?_eq_none (by simp only [List.length_singleton]; omega)
      rw [List.getElem?_append_right (Nat.le_of_lt hgt), hnone1,
        List.getElem?_eq_none (Nat.le_of_lt hgt)]
  have hcell_new : arenaCell { a with tail := v } (arenaLen a) = some value := by
    rw [arenaCell_eq_append hwf']
    have hlenAll : (a.base.values.val ++ a.tail.val).length = arenaLen a := by
      simp [arenaLen, hwf.baseLen]
    simp only [hval, ← List.append_assoc, ← hlenAll, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero]
  refine ⟨hwf', ?_, hlen, hcell_new, hcell_other⟩
  intro i x hx
  by_cases heq : i = arenaLen a
  · subst heq
    have hlt := arenaCell_some_lt hwf hx
    omega
  · rw [hcell_other i heq]; exact hx

/-- Exact specification of `verified_arena.Arena.fork`: requires an empty tail and produces a
private fork with identical `InMemoryArenaWF`, identical length, and identical cells at every index. -/
theorem arena_fork_spec {α : Type} [ArenaRecord α] {a a' : verified_arena.Arena α}
    (hwf : InMemoryArenaWF a)
    (h : verified_arena.Arena.fork a = ok a') :
    a.tail.val = [] ∧
    a'.private = true ∧
    InMemoryArenaWF a' ∧
    arenaLen a' = arenaLen a ∧
    ∀ i, arenaCell a' i = arenaCell a i := by
  unfold verified_arena.Arena.fork at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  have hbEq : b = a.tail.val.isEmpty := by
    simp only [alloc.vec.Vec.is_empty] at hb
    exact (Result.ok_injective hb).symm
  subst hbEq
  obtain ⟨_, hassert, h2⟩ := bind_eq_ok h1
  have hempty : a.tail.val = [] := by
    simp only [massert] at hassert
    split at hassert
    · next htrue => exact List.isEmpty_iff.mp htrue
    · simp at hassert
  obtain ⟨_, _, h2'⟩ := bind_eq_ok h2
  obtain ⟨arc, harc, hret⟩ := bind_eq_ok h2'
  have harcEq : arc = a.base := by
    simp only [lift, alloc.sync.Arc.clone] at harc
    exact (Result.ok_injective harc).symm
  subst harcEq
  cases Result.ok_injective hret
  have hwf' : InMemoryArenaWF { base := a.base, tail := alloc.vec.Vec.new α, «private» := true, leases := 0#usize } := {
    unpacked := hwf.unpacked
    baseLen := hwf.baseLen
    bounded := by simpa [arenaLen, hempty] using hwf.bounded
  }
  refine ⟨hempty, rfl, hwf', ?_, ?_⟩
  · simp [arenaLen, hempty]
  · intro i
    rw [arenaCell_eq_append hwf', arenaCell_eq_append hwf]
    simp [hempty]

/-- Exact specification of `storage.Base.append` on an unpacked base: concatenates `tail` into
`base.values`, empties `tail`, and preserves `base.flat = none` and `base.len = base.values.length`. -/
theorem storage_base_append_spec {α : Type}
    {b b' : storage.Base α} {tail tail' : alloc.vec.Vec α}
    (hflat : b.flat = none) (hbound : b.len.val + tail.val.length ≤ Usize.max)
    (h : storage.Base.append b tail = ok (b', tail')) :
    b'.flat = none ∧
    b'.len.val = b.len.val + tail.val.length ∧
    b'.values.val = b.values.val ++ tail.val ∧
    tail'.val = [] := by
  unfold storage.Base.append at h
  have hlen' := usize_wrapping_add_val b.len (alloc.vec.Vec.len tail) hbound
  simp only [hflat, lift, bind_ok] at h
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
      cases Result.ok_injective h4
      exact ⟨rfl, hlen', by simp [hnil], hnil⟩
    · obtain ⟨⟨v1, t1⟩, happ, hret⟩ := bind_eq_ok h4
      cases Result.ok_injective hret
      simp only [alloc.vec.Vec.append] at happ
      split at happ
      · cases Result.ok_injective happ
        exact ⟨rfl, hlen', by simp [hnil], rfl⟩
      · simp at happ
  · have heFalse : b.values.val.isEmpty = false := Bool.eq_false_iff.mpr he
    simp only [heFalse, Bool.false_eq_true, ↓reduceIte] at h2
    obtain ⟨⟨v1, t1⟩, happ, hret⟩ := bind_eq_ok h2
    cases Result.ok_injective hret
    simp only [alloc.vec.Vec.append] at happ
    split at happ
    · cases Result.ok_injective happ
      exact ⟨rfl, hlen', by simp, rfl⟩
    · simp at happ

/-- Exact specification of `verified_arena.Arena.freeze` given the `Arc.get_mut` contract
(either `none` leaving the base unchanged, or `some a.base` whose backward map writes back the
updated base): `freeze` always preserves `InMemoryArenaWF`, `arenaLen`, and every `arenaCell`. -/
theorem arena_freeze_spec {α : Type} [ArenaRecord α] {a a' : verified_arena.Arena α} {froze : Bool}
    (hwf : InMemoryArenaWF a)
    (hArcGetMut : ∀ (x : storage.Base α) (o : Option (storage.Base α)) (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (h : verified_arena.Arena.freeze a = ok (froze, a')) :
    InMemoryArenaWF a' ∧
    arenaLen a' = arenaLen a ∧
    (froze = true → a'.tail.val = []) ∧
    ∀ i, arenaCell a' i = arenaCell a i := by
  unfold verified_arena.Arena.freeze at h
  obtain ⟨isEmp, hisEmp, h1⟩ := bind_eq_ok h
  have hisEmpEq : isEmp = a.tail.val.isEmpty := by
    simp only [alloc.vec.Vec.is_empty] at hisEmp
    exact (Result.ok_injective hisEmp).symm
  subst hisEmpEq
  by_cases he : a.tail.val.isEmpty = true
  · simp only [he, ↓reduceIte] at h1
    cases Result.ok_injective h1
    exact ⟨hwf, rfl, fun _ => List.isEmpty_iff.mp he, fun _ => rfl⟩
  · have heFalse : a.tail.val.isEmpty = false := Bool.eq_false_iff.mpr he
    simp only [heFalse, Bool.false_eq_true, ↓reduceIte] at h1
    by_cases hpriv : a.private = true
    · simp only [hpriv, ↓reduceIte] at h1
      cases Result.ok_injective h1
      exact ⟨hwf, rfl, (fun hc => by cases hc), fun _ => rfl⟩
    · have hprivFalse : a.private = false := Bool.eq_false_iff.mpr hpriv
      simp only [hprivFalse, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases hlease : a.leases > 0#usize
      · simp only [hlease, ↓reduceIte] at h1
        cases Result.ok_injective h1
        exact ⟨hwf, rfl, (fun hc => by cases hc), fun _ => rfl⟩
      · simp only [hlease, ↓reduceIte] at h1
        obtain ⟨⟨base0, backEx⟩, hex, h2⟩ := bind_eq_ok h1
        unfold verified_exclusive.arc_exclusive_mut at hex
        obtain ⟨⟨o, back⟩, hgm, hex1⟩ := bind_eq_ok hex
        rcases hArcGetMut a.base o back hgm with ⟨rfl, _⟩ | ⟨rfl, hback⟩
        · obtain ⟨_, hexp, _⟩ := bind_eq_ok hex1
          simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
        · obtain ⟨⟨t0, expBack⟩, hexp, hex2⟩ := bind_eq_ok hex1
          simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
          rcases Prod.mk.inj (Result.ok_injective hexp) with ⟨rfl, rfl⟩
          rcases Prod.mk.inj (Result.ok_injective hex2) with ⟨rfl, rfl⟩
          obtain ⟨⟨b1, v1⟩, happ, hret⟩ := bind_eq_ok h2
          have ⟨hf1, hl1, hv1, ht1⟩ := storage_base_append_spec hwf.unpacked hwf.bounded happ
          change ok (true, { base := back (some b1), tail := v1, «private» := false, leases := a.leases }) = ok (froze, a') at hret
          rw [hback b1] at hret
          cases Result.ok_injective hret
          have hlen' : arenaLen { base := b1, tail := v1, «private» := false, leases := a.leases } = arenaLen a := by
            simp [arenaLen, hl1, ht1]
          have hwf' : InMemoryArenaWF { base := b1, tail := v1, «private» := false, leases := a.leases } := {
            unpacked := hf1
            baseLen := by rw [hl1, hv1, List.length_append, ← hwf.baseLen]
            bounded := by rw [hlen']; exact hwf.bounded
          }
          refine ⟨hwf', hlen', fun _ => ht1, fun i => ?_⟩
          rw [arenaCell_eq_append hwf', arenaCell_eq_append hwf]
          simp [hv1, ht1]

/-! ### Name-key arena decoding lemmas (`Leap.EndStatement.NameKeyDenotes`) -/

theorem _root_.Leap.EndStatement.NameKeyDenotes.functional {keys : Nat → Option env.NameKey} {u : U32} {n₁ n₂ : Lean.Name}
    (h₁ : NameKeyDenotes keys u n₁) (h₂ : NameKeyDenotes keys u n₂) : n₁ = n₂ := by
  induction h₁ generalizing n₂ with
  | root hk =>
    cases h₂ with
    | root _ => rfl
    | str hk' _ _ => rw [hk] at hk'; cases hk'
    | num hk' _ => rw [hk] at hk'; cases hk'
  | str hk hs _ ih =>
    cases h₂ with
    | root hk' => rw [hk] at hk'; cases hk'
    | str hk' hs' hp' =>
      rw [hk] at hk'; cases Option.some.inj hk'
      rw [hs] at hs'; cases Option.some.inj hs'
      rw [ih hp']
    | num hk' _ => rw [hk] at hk'; cases hk'
  | num hk _ ih =>
    cases h₂ with
    | root hk' => rw [hk] at hk'; cases hk'
    | str hk' _ _ => rw [hk] at hk'; cases hk'
    | num hk' hp' =>
      rw [hk] at hk'; cases Option.some.inj hk'
      rw [ih hp']

theorem _root_.Leap.EndStatement.NameKeyDenotes.mono {a b : verified_arena.Arena env.NameKey} {u : U32} {nm : Lean.Name}
    (he : ArenaExtends a b) (h : NameKeyDenotes (arenaCell a) u nm) :
    NameKeyDenotes (arenaCell b) u nm := by
  induction h with
  | root hk => exact .root (he _ _ hk)
  | str hk hs _ ih => exact .str (he _ _ hk) hs ih
  | num hk _ ih => exact .num (he _ _ hk) ih

/-! ### Universe-level arena decoding (`level_ast.Univ` → `Metalean.RawLevel` / `Metalean.Level`) -/

/-- Well-scoped universe handle check matching `verified_level_scope.allowed`. -/
inductive SafeScopedUniv (levels : Nat → Option level_ast.Univ) (ps : List U32) : U32 → Prop where
  | zero {l : U32} :
      levels l.val = some .Zero → SafeScopedUniv levels ps l
  | param {l nm : U32} :
      levels l.val = some (.Param nm) → nm ∈ ps → SafeScopedUniv levels ps l
  | succ {l a : U32} :
      levels l.val = some (.Succ a) → SafeScopedUniv levels ps a → SafeScopedUniv levels ps l
  | max {l a b : U32} :
      levels l.val = some (.Max a b) →
      SafeScopedUniv levels ps a → SafeScopedUniv levels ps b → SafeScopedUniv levels ps l
  | imax {l a b : U32} :
      levels l.val = some (.IMax a b) →
      SafeScopedUniv levels ps a → SafeScopedUniv levels ps b → SafeScopedUniv levels ps l

theorem _root_.Leap.EndStatement.RawUnivDenotes.functional {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {l : U32} {r₁ r₂ : RawLevel ps.length}
    (h₁ : RawUnivDenotes levels ps hnodup l r₁) (h₂ : RawUnivDenotes levels ps hnodup l r₂) :
    r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | zero hl =>
    cases h₂ with
    | zero _ => rfl
    | param h _ | succ h _ | max h _ _ | imax h _ _ => rw [hl] at h; cases h
  | param hl hi =>
    cases h₂ with
    | param hl' hi' =>
      rw [hl] at hl'; cases Option.some.inj hl'
      have hidx : _ = _ := (List.Nodup.getElem_inj_iff hnodup).mp (hi.trans hi'.symm)
      exact congrArg RawLevel.param (Fin.ext hidx)
    | zero h | succ h _ | max h _ _ | imax h _ _ => rw [hl] at h; cases h
  | succ hl _ ih =>
    cases h₂ with
    | succ hl' ha' => rw [hl] at hl'; cases Option.some.inj hl'; rw [ih ha']
    | zero h | param h _ | max h _ _ | imax h _ _ => rw [hl] at h; cases h
  | max hl _ _ iha ihb =>
    cases h₂ with
    | max hl' ha' hb' => rw [hl] at hl'; cases Option.some.inj hl'; rw [iha ha', ihb hb']
    | zero h | param h _ | succ h _ | imax h _ _ => rw [hl] at h; cases h
  | imax hl _ _ iha ihb =>
    cases h₂ with
    | imax hl' ha' hb' => rw [hl] at hl'; cases Option.some.inj hl'; rw [iha ha', ihb hb']
    | zero h | param h _ | succ h _ | max h _ _ => rw [hl] at h; cases h

theorem _root_.Leap.EndStatement.UnivDenotes.functional {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {l : U32} {u₁ u₂ : Level ps.length}
    (h₁ : UnivDenotes levels ps hnodup l u₁) (h₂ : UnivDenotes levels ps hnodup l u₂) :
    u₁ = u₂ := by
  obtain ⟨r₁, hr₁, rfl⟩ := h₁
  obtain ⟨r₂, hr₂, rfl⟩ := h₂
  rw [RawUnivDenotes.functional hr₁ hr₂]

theorem _root_.Leap.EndStatement.RawUnivDenotes.mono {a b : verified_arena.Arena level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {l : U32} {r : RawLevel ps.length}
    (he : ArenaExtends a b) (h : RawUnivDenotes (arenaCell a) ps hnodup l r) :
    RawUnivDenotes (arenaCell b) ps hnodup l r := by
  induction h with
  | zero hl => exact .zero (he _ _ hl)
  | param hl hi => exact .param (he _ _ hl) hi
  | succ hl _ ih => exact .succ (he _ _ hl) ih
  | max hl _ _ iha ihb => exact .max (he _ _ hl) iha ihb
  | imax hl _ _ iha ihb => exact .imax (he _ _ hl) iha ihb

theorem _root_.Leap.EndStatement.UnivDenotes.mono {a b : verified_arena.Arena level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {l : U32} {u : Level ps.length}
    (he : ArenaExtends a b) (h : UnivDenotes (arenaCell a) ps hnodup l u) :
    UnivDenotes (arenaCell b) ps hnodup l u := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, RawUnivDenotes.mono he hr, rfl⟩

/-! ### Raw term arena decoding (`expr_ast.Node` → `RawTerm`) -/

/-- Raw syntax tree decoded directly from an `expr_ast.Node` arena without name resolution.
De Bruijn indices, free variable handles, level handles, and constant name handles are preserved
literally so lifting/substitution/equality theorems can be proved independently of any environment. -/
inductive RawTerm where
  | bound (idx : Nat)
  | free (fv : U32)
  | sort (l : U32)
  | const (nm : U32) (us : List U32)
  | app (f a : RawTerm)
  | lam (ty body : RawTerm)
  | pi (ty body : RawTerm)
  | letE (ty val body : RawTerm)
  | proj (structNm : U32) (fieldIdx : U32) (s : RawTerm)
  | natLit (n : Nat)
  | strLit (s : String)
  | byteArrayLit (bytes : List UInt8)
  deriving DecidableEq

/-- Inductive decoding of a physical `expr_ast.Node` handle in a node arena into a `RawTerm`. -/
inductive RawTermDenotes (nodes : Nat → Option expr_ast.Node) : U32 → RawTerm → Prop where
  | bound {e idx : U32} :
      nodes e.val = some (.Bound idx) → RawTermDenotes nodes e (.bound idx.val)
  | free {e fv : U32} :
      nodes e.val = some (.Free fv) → RawTermDenotes nodes e (.free fv)
  | sort {e l : U32} :
      nodes e.val = some (.«Sort» l) → RawTermDenotes nodes e (.sort l)
  | const {e nm : U32} {us : expr_ast.universe_args.UniverseArgs} :
      nodes e.val = some (.Const nm us) →
      RawTermDenotes nodes e (.const nm (UniverseArgs.toList us))
  | app {e f a : U32} {rf ra : RawTerm} :
      nodes e.val = some (.App f a) →
      RawTermDenotes nodes f rf → RawTermDenotes nodes a ra →
      RawTermDenotes nodes e (.app rf ra)
  | lam {e t b : U32} {rt rb : RawTerm} :
      nodes e.val = some (.Lam t b) →
      RawTermDenotes nodes t rt → RawTermDenotes nodes b rb →
      RawTermDenotes nodes e (.lam rt rb)
  | pi {e t b : U32} {rt rb : RawTerm} :
      nodes e.val = some (.Pi t b) →
      RawTermDenotes nodes t rt → RawTermDenotes nodes b rb →
      RawTermDenotes nodes e (.pi rt rb)
  | letE {e t v b : U32} {rt rv rb : RawTerm} :
      nodes e.val = some (.Let t v b) →
      RawTermDenotes nodes t rt → RawTermDenotes nodes v rv → RawTermDenotes nodes b rb →
      RawTermDenotes nodes e (.letE rt rv rb)
  | proj {e nm idx s : U32} {rs : RawTerm} :
      nodes e.val = some (.Proj nm idx s) →
      RawTermDenotes nodes s rs →
      RawTermDenotes nodes e (.proj nm idx rs)
  | natLit {e : U32} {n : num_bigint.biguint.BigUint} :
      nodes e.val = some (.Nat n) → RawTermDenotes nodes e (.natLit n.val)
  | strLit {e : U32} {s : String} :
      nodes e.val = some (.Str s) → RawTermDenotes nodes e (.strLit s)
  | byteArrayLit {e : U32} {bs : alloc.sync.Arc (alloc.vec.Vec U8)} :
      nodes e.val = some (.ByteArray bs) →
      RawTermDenotes nodes e (.byteArrayLit (bs.val.map fun b => UInt8.ofNat b.val))

theorem RawTermDenotes.functional {nodes : Nat → Option expr_ast.Node} {e : U32} {r₁ r₂ : RawTerm}
    (h₁ : RawTermDenotes nodes e r₁) (h₂ : RawTermDenotes nodes e r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | bound hn =>
    cases h₂ with
    | bound hn' => rw [hn] at hn'; cases Option.some.inj hn'; rfl
    | free h | sort h | const h | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ | natLit h | strLit h | byteArrayLit h =>
      rw [hn] at h; cases h
  | free hn =>
    cases h₂ with
    | free hn' => rw [hn] at hn'; cases Option.some.inj hn'; rfl
    | bound h | sort h | const h | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ | natLit h | strLit h | byteArrayLit h =>
      rw [hn] at h; cases h
  | sort hn =>
    cases h₂ with
    | sort hn' => rw [hn] at hn'; cases Option.some.inj hn'; rfl
    | bound h | free h | const h | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ | natLit h | strLit h | byteArrayLit h =>
      rw [hn] at h; cases h
  | const hn =>
    cases h₂ with
    | const hn' => rw [hn] at hn'; cases Option.some.inj hn'; rfl
    | bound h | free h | sort h | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ | natLit h | strLit h | byteArrayLit h =>
      rw [hn] at h; cases h
  | app hn _ _ ihf iha =>
    cases h₂ with
    | app hn' hf ha => rw [hn] at hn'; cases Option.some.inj hn'; rw [ihf hf, iha ha]
    | bound h | free h | sort h | const h | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ | natLit h | strLit h | byteArrayLit h =>
      rw [hn] at h; cases h
  | lam hn _ _ iht ihb =>
    cases h₂ with
    | lam hn' ht hb => rw [hn] at hn'; cases Option.some.inj hn'; rw [iht ht, ihb hb]
    | bound h | free h | sort h | const h | app h _ _ | pi h _ _ | letE h _ _ _ | proj h _ | natLit h | strLit h | byteArrayLit h =>
      rw [hn] at h; cases h
  | pi hn _ _ iht ihb =>
    cases h₂ with
    | pi hn' ht hb => rw [hn] at hn'; cases Option.some.inj hn'; rw [iht ht, ihb hb]
    | bound h | free h | sort h | const h | app h _ _ | lam h _ _ | letE h _ _ _ | proj h _ | natLit h | strLit h | byteArrayLit h =>
      rw [hn] at h; cases h
  | letE hn _ _ _ iht ihv ihb =>
    cases h₂ with
    | letE hn' ht hv hb => rw [hn] at hn'; cases Option.some.inj hn'; rw [iht ht, ihv hv, ihb hb]
    | bound h | free h | sort h | const h | app h _ _ | lam h _ _ | pi h _ _ | proj h _ | natLit h | strLit h | byteArrayLit h =>
      rw [hn] at h; cases h
  | proj hn _ ihs =>
    cases h₂ with
    | proj hn' hs => rw [hn] at hn'; cases Option.some.inj hn'; rw [ihs hs]
    | bound h | free h | sort h | const h | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | natLit h | strLit h | byteArrayLit h =>
      rw [hn] at h; cases h
  | natLit hn =>
    cases h₂ with
    | natLit hn' => rw [hn] at hn'; cases Option.some.inj hn'; rfl
    | bound h | free h | sort h | const h | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ | strLit h | byteArrayLit h =>
      rw [hn] at h; cases h
  | strLit hn =>
    cases h₂ with
    | strLit hn' => rw [hn] at hn'; cases Option.some.inj hn'; rfl
    | bound h | free h | sort h | const h | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ | natLit h | byteArrayLit h =>
      rw [hn] at h; cases h
  | byteArrayLit hn =>
    cases h₂ with
    | byteArrayLit hn' => rw [hn] at hn'; cases Option.some.inj hn'; rfl
    | bound h | free h | sort h | const h | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ | natLit h | strLit h =>
      rw [hn] at h; cases h

theorem RawTermDenotes.mono {f g : Nat → Option expr_ast.Node} {e : U32} {r : RawTerm}
    (he : ∀ i x, f i = some x → g i = some x) (h : RawTermDenotes f e r) :
    RawTermDenotes g e r := by
  induction h with
  | bound hn => exact .bound (he _ _ hn)
  | free hn => exact .free (he _ _ hn)
  | sort hn => exact .sort (he _ _ hn)
  | const hn => exact .const (he _ _ hn)
  | app hn _ _ ihf iha => exact .app (he _ _ hn) ihf iha
  | lam hn _ _ iht ihb => exact .lam (he _ _ hn) iht ihb
  | pi hn _ _ iht ihb => exact .pi (he _ _ hn) iht ihb
  | letE hn _ _ _ iht ihv ihb => exact .letE (he _ _ hn) iht ihv ihb
  | proj hn _ ihs => exact .proj (he _ _ hn) ihs
  | natLit hn => exact .natLit (he _ _ hn)
  | strLit hn => exact .strLit (he _ _ hn)
  | byteArrayLit hn => exact .byteArrayLit (he _ _ hn)

end Leap.Refinement.Terms
