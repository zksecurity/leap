module

public import LeapRefinement.Models.Host
public import LeapRefinement.Terms.MapBacking

/-! # Backing frames for map updates and name interning -/

@[expose] public section

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Layered.Check

theorem nameKey_clone (k : env.NameKey) : env.NameKey.Insts.CoreCloneClone.clone k = Result.ok k := by
  cases k <;> simp [env.NameKey.Insts.CoreCloneClone.clone, lift, alloc.sync.Arc.clone,
    core.clone.impls.CloneU32.clone]

section

variable {K V : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K) (S : storage.StableHash K)
  (P : storage.PageRecord (K × V))

/-- `VacantEntry::with_key` on the entry `Map::entry` returns at a key reports that key. -/
theorem map_entry_with_key (C : core.clone.Clone K) (CV : core.clone.Clone V)
    (hC : ∀ x, C.clone x = Result.ok x)
    {m : storage.Map K V} {k kk : K} {ve ve1 : storage.VacantEntry K V}
    {back : storage.Entry K V → storage.Map K V} {wkb : storage.VacantEntry K V → storage.VacantEntry K V}
    (he : storage.Map.entry H E S C CV P m k = Result.ok (.Vacant ve, back))
    (hwk : storage.VacantEntry.with_key H E S C ve = Result.ok ((kk, ve1), wkb)) : kk = k := by
  have hover : storage.Map.overlay_entry H E S C CV P m k = Result.ok (.Vacant ve, back) → kk = k := by
    intro hov
    unfold storage.Map.overlay_entry at hov
    obtain ⟨o, -, hov⟩ := bind_eq_ok hov
    cases o with
    | some x =>
      obtain ⟨_, _, hov⟩ := bind_eq_ok hov
      cases (Prod.mk.inj (Result.ok_injective hov)).1
    | none =>
      obtain ⟨hv, -⟩ := Prod.mk.inj (Result.ok_injective hov)
      cases hv
      unfold storage.VacantEntry.with_key at hwk
      obtain ⟨t, ht, hwk⟩ := bind_eq_ok hwk
      rw [hC] at ht
      cases Result.ok_injective ht
      exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hwk)).1).1.symm
  unfold storage.Map.entry at he
  obtain ⟨_, -, he⟩ := bind_eq_ok he
  split at he
  · split at he
    · unfold storage.Map.local_entry at he
      obtain ⟨⟨en, eb⟩, hent, he⟩ := bind_eq_ok he
      cases en with
      | Occupied o =>
        obtain ⟨_, _, he⟩ := bind_eq_ok he
        obtain ⟨_, _, he⟩ := bind_eq_ok he
        cases (Prod.mk.inj (Result.ok_injective he)).1
      | Vacant ent =>
        obtain ⟨hv, -⟩ := Prod.mk.inj (Result.ok_injective he)
        cases hv
        unfold std.collections.hash.map.HashMap.entry at hent
        obtain ⟨found, hf, hent⟩ := bind_eq_ok hent
        cases found with
        | some p => cases (Prod.mk.inj (Result.ok_injective hent)).1
        | none =>
          by_cases hsz : m.«local».contents.entries.length + 1 ≤ Usize.max
          · simp only [hsz, ↓reduceDIte] at hent
            obtain ⟨he1, -⟩ := Prod.mk.inj (Result.ok_injective hent)
            cases he1
            unfold storage.VacantEntry.with_key at hwk
            obtain ⟨t, ht, hwk⟩ := bind_eq_ok hwk
            simp only [std.collections.hash.map.VacantEntry.key] at ht
            cases Result.ok_injective ht
            obtain ⟨c, hc, hwk⟩ := bind_eq_ok hwk
            rw [hC] at hc
            cases Result.ok_injective hc
            exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hwk)).1).1.symm
          · simp only [hsz, ↓reduceDIte] at hent
            simp at hent
    · exact hover he
  · exact hover he

end

/-- Inserting at a vacant entry keeps a map's flat table. -/
theorem map_entry_vacant_flat {K V : Type} {P : storage.PageRecord (K × V)} {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {C : core.clone.Clone K} {CV : core.clone.Clone V} {m : storage.Map K V} {k kk : K} {v : V}
    {ve ve1 ve2 : storage.VacantEntry K V} {back : storage.Entry K V → storage.Map K V}
    {wkb : storage.VacantEntry K V → storage.VacantEntry K V}
    (he : storage.Map.entry H E S C CV P m k = Result.ok (.Vacant ve, back))
    (hwk : storage.VacantEntry.with_key H E S C ve = Result.ok ((kk, ve1), wkb))
    (hins : storage.VacantEntry.insert H E S C P ve1 v = Result.ok ve2) :
    (back (.Vacant (wkb ve2))).flat = m.flat := by
  have hover : storage.Map.overlay_entry H E S C CV P m k = Result.ok (.Vacant ve, back) →
      (back (.Vacant (wkb ve2))).flat = m.flat := by
    intro hov
    unfold storage.Map.overlay_entry at hov
    obtain ⟨o, -, hov⟩ := bind_eq_ok hov
    cases o with
    | some x =>
      obtain ⟨_, _, hov⟩ := bind_eq_ok hov
      cases (Prod.mk.inj (Result.ok_injective hov)).1
    | none =>
      obtain ⟨hv, hb⟩ := Prod.mk.inj (Result.ok_injective hov)
      cases hv
      subst hb
      unfold storage.VacantEntry.with_key at hwk
      obtain ⟨t, _, hwk⟩ := bind_eq_ok hwk
      obtain ⟨hk1, hw1⟩ := Prod.mk.inj (Result.ok_injective hwk)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk1
      subst hw1
      unfold storage.VacantEntry.insert at hins
      obtain ⟨map1, hmi, hins⟩ := bind_eq_ok hins
      cases Result.ok_injective hins
      exact map_insert_flat hmi
  unfold storage.Map.entry at he
  obtain ⟨_, -, he⟩ := bind_eq_ok he
  split at he
  · split at he
    · unfold storage.Map.local_entry at he
      obtain ⟨⟨e, eb⟩, _, he⟩ := bind_eq_ok he
      cases e with
      | Occupied o =>
        obtain ⟨_, _, he⟩ := bind_eq_ok he
        obtain ⟨_, _, he⟩ := bind_eq_ok he
        cases (Prod.mk.inj (Result.ok_injective he)).1
      | Vacant ent =>
        obtain ⟨_, hb⟩ := Prod.mk.inj (Result.ok_injective he)
        subst hb
        rfl
    · exact hover he
  · exact hover he
/-- Returning an occupied entry keeps a map's flat table. -/
theorem map_entry_occupied_flat {K V : Type} {P : storage.PageRecord (K × V)} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {C : core.clone.Clone K} {CV : core.clone.Clone V} {m : storage.Map K V}
    {k : K} {x : V} {back : storage.Entry K V → storage.Map K V}
    (he : storage.Map.entry H E S C CV P m k = Result.ok (.Occupied x, back)) :
    (back (.Occupied x)).flat = m.flat := by
  have hover : storage.Map.overlay_entry H E S C CV P m k = Result.ok (.Occupied x, back) →
      (back (.Occupied x)).flat = m.flat := by
    intro hov
    unfold storage.Map.overlay_entry at hov
    obtain ⟨o, -, hov⟩ := bind_eq_ok hov
    cases o with
    | none => cases (Prod.mk.inj (Result.ok_injective hov)).1
    | some y =>
      obtain ⟨_, _, hov⟩ := bind_eq_ok hov
      obtain ⟨_, hb⟩ := Prod.mk.inj (Result.ok_injective hov)
      subst hb
      rfl
  unfold storage.Map.entry at he
  obtain ⟨_, -, he⟩ := bind_eq_ok he
  split at he
  · split at he
    · unfold storage.Map.local_entry at he
      obtain ⟨⟨e, eb⟩, _, he⟩ := bind_eq_ok he
      cases e with
      | Occupied o =>
        obtain ⟨_, _, he⟩ := bind_eq_ok he
        obtain ⟨_, _, he⟩ := bind_eq_ok he
        obtain ⟨_, hb⟩ := Prod.mk.inj (Result.ok_injective he)
        subst hb
        rfl
      | Vacant ent => cases (Prod.mk.inj (Result.ok_injective he)).1
    · exact hover he
  · exact hover he

theorem arena_push_backing {α : Type} {a a' : verified_arena.Arena α} {x : α}
    (h : verified_arena.Arena.push a x = Result.ok a') : a'.leases = a.leases ∧ a'.base = a.base := by
  unfold verified_arena.Arena.push at h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl⟩

/-- `Map::insert_if_absent` preserves a map's flat table. -/
theorem map_insert_if_absent_flat {K V : Type} {hH : core.hash.Hash K} {hE : core.cmp.Eq K}
    {hS : storage.StableHash K} {hC : core.clone.Clone K} {P : storage.PageRecord (K × V)}
    {m m' : storage.Map K V} {k : K} {v : V} {b : Bool}
    (h : storage.Map.insert_if_absent hH hE hS hC P m k v = Result.ok (b, m')) : m'.flat = m.flat := by
  unfold storage.Map.insert_if_absent at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  cases s with
  | inl mm =>
    have heq : mm = m := by
      split at hs
      · split at hs
        · obtain ⟨⟨entry, _⟩, -, hs⟩ := bind_eq_ok hs
          cases entry with
          | Occupied _ => cases Result.ok_injective hs
          | Vacant _ =>
            obtain ⟨⟨_, _⟩, -, hs⟩ := bind_eq_ok hs
            cases Result.ok_injective hs
        · exact (Sum.inl.inj (Result.ok_injective hs)).symm
      · exact (Sum.inl.inj (Result.ok_injective hs)).symm
    subst mm
    simp only at h
    obtain ⟨b1, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
    · obtain ⟨m1, hm1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact map_insert_flat hm1
  | inr p =>
    simp only at h
    cases Result.ok_injective h
    split at hs
    · dsimp only at hs
      split at hs
      · obtain ⟨⟨e, eb⟩, -, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
        simp only [Aeneas.Std.uncurry_apply_pair] at hs
        split at hs
        · cases Result.ok_injective hs; rfl
        · obtain ⟨_, -, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
          cases Result.ok_injective hs; rfl
      · cases Result.ok_injective hs
    · cases Result.ok_injective hs

/-- `record_new_name` with every display tracked pushes the key and the display and may rewrite the
name map (keeping whether it is mapped), its ledger's label and the label counter; the checking
cache is dropped. -/
theorem record_new_name_frame {ev ev' : env.Environment} {n n' : U32} {key : env.NameKey}
    {display : alloc.sync.Arc Str}
    (h : env.Environment.record_new_name ev n key display true = Result.ok (n', ev')) :
    ∃ (names : verified_arena.Arena (alloc.sync.Arc Str)) (keys : verified_arena.Arena env.NameKey)
      (map : alloc.sync.Arc (storage.Map (alloc.sync.Arc Str) U32)) (ledger : env.MapLedger) (label : U64),
      ev' = { ev with
        names := names
        name_keys := keys
        name_map := map
        checking_cache := none
        names_ledger := ledger
        last_label := label } ∧
      names.leases = ev.names.leases ∧ names.base = ev.names.base ∧
      keys.leases = ev.name_keys.leases ∧ keys.base = ev.name_keys.base ∧
      map.flat = ev.name_map.flat ∧ ledger.holders = ev.names_ledger.holders := by
  unfold env.Environment.record_new_name at h
  obtain ⟨a, ha, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨hal, hab⟩ := arena_push_backing ha
  simp only [↓reduceIte, bind_ok] at h
  obtain ⟨a1, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a2, ha2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨ha2l, ha2b⟩ := arena_push_backing ha2
  obtain ⟨b, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · obtain ⟨m, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨b1, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨a2, a, ev.name_map, ev.names_ledger, ev.last_label, rfl, ha2l, ha2b, hal, hab, rfl, rfl⟩
    · obtain ⟨⟨m1, back⟩, hmm, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨m2, hm2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      unfold env.Environment.name_map_mut at hmm
      obtain ⟨⟨i, i1⟩, -, hmm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hmm
      obtain ⟨⟨mm, mb⟩, hmk, hmm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hmm
      simp only [alloc.sync.Arc.make_mut] at hmk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmk)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
      exact ⟨a2, a, m2, _, i1, rfl, ha2l, ha2b, hal, hab, map_insert_flat hm2, rfl⟩
  · obtain ⟨⟨o, gb⟩, hgm, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    rw [alloc.sync.Arc.get_mut.eq_source] at hgm
    simp only [alloc.sync.Arc.get_mut.source] at hgm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hgm)
    obtain ⟨⟨b1, map1⟩, hia, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    have hmf := map_insert_if_absent_flat hia
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · obtain ⟨⟨i, i1⟩, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨a2, a, map1, _, i1, rfl, ha2l, ha2b, hal, hab, hmf, rfl⟩
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨a2, a, map1, ev.names_ledger, ev.last_label, rfl, ha2l, ha2b, hal, hab, hmf, rfl⟩

/-- `intern_name_in` with every display tracked, at a non-root key: an existing key only rewrites the
interning map; a fresh one also records the name (`record_new_name_frame`). -/
theorem intern_name_in_frame {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {buf buf' : String} (hk : key ≠ .Root)
    (h : env.Environment.intern_name_in ev key buf true = Result.ok (n, ev', buf')) :
    ∃ (names : verified_arena.Arena (alloc.sync.Arc Str)) (keys : verified_arena.Arena env.NameKey)
      (map : alloc.sync.Arc (storage.Map (alloc.sync.Arc Str) U32)) (intern : storage.Map env.NameKey U32)
      (cache : Option (alloc.sync.Arc env.CheckingCache)) (ledger : env.MapLedger) (label : U64),
      ev' = { ev with
        names := names
        name_keys := keys
        name_map := map
        name_intern := intern
        checking_cache := cache
        names_ledger := ledger
        last_label := label } ∧
      (cache = ev.checking_cache ∨ cache = none) ∧
      names.leases = ev.names.leases ∧ names.base = ev.names.base ∧
      keys.leases = ev.name_keys.leases ∧ keys.base = ev.name_keys.base ∧
      map.flat = ev.name_map.flat ∧ intern.flat = ev.name_intern.flat ∧
      ledger.holders = ev.names_ledger.holders := by
  unfold env.Environment.intern_name_in at h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨nn, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨e, eb⟩, he, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · rename_i found
    obtain ⟨-, rfl, -⟩ := (by simpa using (Result.ok_injective h).symm :
      n = found ∧ ev' = _ ∧ buf' = buf)
    exact ⟨ev.names, ev.name_keys, ev.name_map, eb (.Occupied found), ev.checking_cache, ev.names_ledger,
      ev.last_label, rfl, .inl rfl, rfl, rfl, rfl, rfl, rfl, map_entry_occupied_flat he, rfl⟩
  · rename_i entry
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, hwk, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    have hkey : key1 = key := by
      apply map_entry_with_key (hC := nameKey_clone) (he := he) (hwk := hwk)
    obtain ⟨(s : Sum (String × env.NameKey × alloc.sync.Arc Str) (U32 × env.Environment × String)), hs, h⟩ :=
      Leap.Refinement.Fixpoint.bind_eq_ok h
    cases s with
    | inr t =>
      cases key1 with
      | Root => exact absurd hkey.symm hk
      | Str pre part =>
        obtain ⟨_, -, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
        cases Result.ok_injective hs
      | Num pre i1 =>
        obtain ⟨_, -, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
        cases Result.ok_injective hs
    | inl t =>
      obtain ⟨buf1, key2, display⟩ := t
      simp only at h
      obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨_, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨entry2, hins, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨⟨found, self1⟩, hrec, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      obtain ⟨-, rfl, -⟩ := (by simpa using (Result.ok_injective h).symm :
        n = found ∧ ev' = self1 ∧ buf' = buf1)
      obtain ⟨names, keys, map, ledger, label, rfl, h1, h2, h3, h4, h5, h6⟩ := record_new_name_frame hrec
      exact ⟨names, keys, map, _, none, ledger, label, rfl, .inr rfl, h1, h2, h3, h4, h5,
        map_entry_vacant_flat he hwk hins, h6⟩

end Layered.Check
