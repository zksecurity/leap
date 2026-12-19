module

public import Kernel
public import LeapRefinement.Fixpoint

/-!
# Source-level backing preservation for `storage.Map` and `verified_interner.Interner`

Single source-only home for the exclusive-borrow projection facts and the backing-preservation
lemmas of `storage.Map.{insert, remove}` and `verified_interner.Interner.{insert, remove}`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Leap.Refinement.Terms

/-- The exclusive borrow returns the same base it was given. -/
theorem arc_exclusive_mut_fst {T : Type} {a : alloc.sync.Arc T}
    {r : T × (T → alloc.sync.Arc T)}
    (h : verified_exclusive.arc_exclusive_mut a = ok r) : r.1 = a := by
  unfold verified_exclusive.arc_exclusive_mut at h
  rw [alloc.sync.Arc.get_mut.eq_source] at h
  simp [alloc.sync.Arc.get_mut.source, core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at h
  rw [← h]

/-- The write-back of `arc_exclusive_mut` on the source is the identity: the underlying
`Arc::get_mut` never returns `none` there, so its restore function puts back what it was given. -/
theorem arc_exclusive_mut_snd {T : Type} {a : alloc.sync.Arc T}
    {r : T × (T → alloc.sync.Arc T)}
    (h : verified_exclusive.arc_exclusive_mut a = ok r) : ∀ x, r.2 x = x := by
  unfold verified_exclusive.arc_exclusive_mut at h
  rw [alloc.sync.Arc.get_mut.eq_source] at h
  simp [alloc.sync.Arc.get_mut.source, core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at h
  intro x
  rw [← h]

/-- Combined projection of `arc_exclusive_mut`: returns `a` and its write-back is the identity. -/
theorem arc_exclusive_mut_eq {T : Type} {a : alloc.sync.Arc T} {t : T}
    {back : T → alloc.sync.Arc T}
    (h : verified_exclusive.arc_exclusive_mut a = ok (t, back)) : t = a ∧ ∀ y, back y = y :=
  ⟨arc_exclusive_mut_fst h, arc_exclusive_mut_snd h⟩

/-- The non-private part of a map stays fixed throughout a transaction. -/
def _root_.Kernel.storage.Map.backing {K V : Type} (m : storage.Map K V) := (m.flat, m.layers)

/-- Before changing the private tables, insertion can adjust only the visible count. -/
theorem map_insert_len {K V : Type} {m next : storage.Map K V} {b : Bool} {test : Result Bool}
    (h : (if b then ok m else do
      let hit ← test
      if hit then ok m else do
        let n ← lift (Usize.wrapping_add m.len 1#usize)
        ok { m with len := n }) = ok next) :
    ∃ n, next = { m with len := n } := by
  split at h
  · exact ⟨m.len, (Result.ok_injective h).symm⟩
  · obtain ⟨hit, -, h⟩ := bind_eq_ok h
    split at h
    · exact ⟨m.len, (Result.ok_injective h).symm⟩
    · obtain ⟨n, -, h⟩ := bind_eq_ok h
      exact ⟨n, (Result.ok_injective h).symm⟩

/-- `storage.Map.insert` preserves the sealed layers and image: every return updates only `local`, `removed`, `len`, or `undo`. -/
theorem map_insert_backing {K V : Type} {hash : core.hash.Hash K} {eq : core.cmp.Eq K}
    {sh : storage.StableHash K} {cl : core.clone.Clone K} {rec : storage.PageRecord (K × V)}
    {m m' : storage.Map K V} {k : K} {v : V}
    (h : storage.Map.insert hash eq sh cl rec m k v = ok m') : m'.backing = m.backing := by
  unfold storage.Map.insert at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr mm =>
    cases Result.ok_injective h
    split at hs
    · dsimp only at hs
      split at hs
      · obtain ⟨⟨_, hm⟩, -, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs; rfl
      · simp at hs
    · simp at hs
  | inl mm =>
    have heq : mm = m := by
      split at hs
      · split at hs
        · obtain ⟨⟨_, _⟩, -, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
        · exact (Sum.inl.inj (Result.ok_injective hs)).symm
      · exact (Sum.inl.inj (Result.ok_injective hs)).symm
    subst mm
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    obtain ⟨next, hn, h⟩ := bind_eq_ok h
    obtain ⟨n, rfl⟩ := map_insert_len hn
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨uk, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
    cases uk with
    | none => cases Result.ok_injective h; rfl
    | some _ =>
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; rfl

/-- `storage.Map.remove` preserves the sealed layers and image, whether the key is present or absent and whether an undo log is active. -/
theorem map_remove_backing {K V : Type}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K} {C : core.clone.Clone K}
    {P : storage.PageRecord (K × V)} {m m' : storage.Map K V} {key : K} {found : Bool}
    (h : storage.Map.remove H E S C P m key = ok (found, m')) :
    m'.backing = m.backing := by
  unfold storage.Map.remove at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr v =>
    dsimp only at h
    have hv : m' = v.2 := congrArg Prod.snd (Result.ok_injective h).symm
    rw [hv]
    split at hs
    · dsimp only at hs
      split at hs
      · obtain ⟨⟨_, _⟩, _, hs⟩ := bind_eq_ok hs
        simp only [Aeneas.Std.uncurry_apply_pair] at hs
        cases Result.ok_injective hs
        rfl
      · cases Result.ok_injective hs
    · cases Result.ok_injective hs
  | inl mm =>
    have heq : mm = m := by
      split at hs
      · split at hs
        · obtain ⟨⟨_, _⟩, -, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
        · exact (Sum.inl.inj (Result.ok_injective hs)).symm
      · exact (Sum.inl.inj (Result.ok_injective hs)).symm
    subst mm
    dsimp only at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases hu : m.undo with
      | none =>
        rw [hu] at h
        cases Result.ok_injective h
        rfl
      | some undo =>
        rw [hu] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        rfl
    · cases Result.ok_injective h
      rfl

theorem map_insert_flat {K V : Type} {hash : core.hash.Hash K} {eq : core.cmp.Eq K}
    {sh : storage.StableHash K} {cl : core.clone.Clone K} {rec : storage.PageRecord (K × V)}
    {m m' : storage.Map K V} {k : K} {v : V}
    (h : storage.Map.insert hash eq sh cl rec m k v = ok m') : m'.flat = m.flat :=
  congrArg Prod.fst (map_insert_backing h)

theorem map_remove_flat {K V : Type}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K} {C : core.clone.Clone K}
    {P : storage.PageRecord (K × V)} {m m' : storage.Map K V} {key : K} {found : Bool}
    (h : storage.Map.remove H E S C P m key = ok (found, m')) : m'.flat = m.flat :=
  congrArg Prod.fst (map_remove_backing h)

/-- `verified_interner.Interner.insert` preserves the flat backing map of `self.base`. -/
theorem interner_insert_flat {K V : Type}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K} {C : core.clone.Clone K}
    {P : storage.PageRecord (K × V)} {self next : verified_interner.Interner K V}
    {key : K} {value : V}
    (h : verified_interner.Interner.insert H E S C P self key value = ok next) :
    (alloc.sync.Arc.deref next.base).flat = (alloc.sync.Arc.deref self.base).flat := by
  unfold verified_interner.Interner.insert at h
  by_cases hp : self.private = true
  · rw [ite_eq_left hp] at h
    obtain ⟨⟨_, hm⟩, _, h⟩ := bind_eq_ok h
    have hnext : next = { self with tail := hm } := (Result.ok_injective h).symm
    rw [hnext]
  · rw [ite_eq_right hp] at h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    by_cases hb : b = true
    · rw [ite_eq_left hb] at h
      by_cases hl : self.leases > 0#usize
      · rw [ite_eq_left hl] at h
        obtain ⟨⟨_, hm⟩, _, h⟩ := bind_eq_ok h
        have hnext : next = { self with tail := hm } := (Result.ok_injective h).symm
        rw [hnext]
      · rw [ite_eq_right hl] at h
        obtain ⟨⟨m, back⟩, hex, h⟩ := bind_eq_ok h
        obtain ⟨m1, hins, h⟩ := bind_eq_ok h
        have hnext : next = { self with base := back m1 } := (Result.ok_injective h).symm
        have hfst : m = self.base := arc_exclusive_mut_fst hex
        have hsnd : back m1 = m1 := arc_exclusive_mut_snd hex m1
        rw [hnext]
        change (alloc.sync.Arc.deref (back m1)).flat = (alloc.sync.Arc.deref self.base).flat
        rw [hsnd, ← hfst]
        exact map_insert_flat hins
    · rw [ite_eq_right hb] at h
      obtain ⟨⟨_, hm⟩, _, h⟩ := bind_eq_ok h
      have hnext : next = { self with tail := hm } := (Result.ok_injective h).symm
      rw [hnext]

/-- `verified_interner.Interner.remove` preserves the flat backing map of `self.base`. -/
theorem interner_remove_flat {K V : Type}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K} {C : core.clone.Clone K}
    {P : storage.PageRecord (K × V)} {self next : verified_interner.Interner K V}
    {key : K} {found : Bool}
    (h : verified_interner.Interner.remove H E S C P self key = ok (found, next)) :
    (alloc.sync.Arc.deref next.base).flat = (alloc.sync.Arc.deref self.base).flat := by
  unfold verified_interner.Interner.remove at h
  obtain ⟨⟨o, hm⟩, _, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  by_cases h1 : core.option.Option.is_some o = true
  · rw [ite_eq_left h1] at h
    have hnext : next = { self with tail := hm } := congrArg Prod.snd (Result.ok_injective h).symm
    rw [hnext]
  · rw [ite_eq_right h1] at h
    by_cases h2 : self.private = true
    · rw [ite_eq_left h2] at h
      have hnext : next = { self with tail := hm } := congrArg Prod.snd (Result.ok_injective h).symm
      rw [hnext]
    · rw [ite_eq_right h2] at h
      by_cases h3 : self.leases > 0#usize
      · rw [ite_eq_left h3] at h
        have hnext : next = { self with tail := hm } := congrArg Prod.snd (Result.ok_injective h).symm
        rw [hnext]
      · rw [ite_eq_right h3] at h
        obtain ⟨⟨m, back⟩, hex, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨⟨_, m1⟩, hrem, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        have hnext : next = { self with base := back m1, tail := hm } :=
          congrArg Prod.snd (Result.ok_injective h).symm
        rw [hnext]
        have hm1 : m1.flat = m.flat := map_remove_flat hrem
        have hfst : m = self.base := arc_exclusive_mut_fst hex
        have hsnd : back m1 = m1 := arc_exclusive_mut_snd hex m1
        change (alloc.sync.Arc.deref (back m1)).flat = (alloc.sync.Arc.deref self.base).flat
        rw [hsnd, ← hfst]
        exact hm1

end Leap.Refinement.Terms
