import Layered.Check.EnvBacking
import Layered.Check.EnvOK
import LeapRefinement.Models.Host

/-!
# Map Insertion

`storage::Map::insert` (`storage.rs:482-496`) writes the key to the local hash map and drops it from
the removed set, leaving the flat base as it is. For keys with lawful equality, a lookup after an
insertion returns the inserted value at the key and the earlier lookup everywhere else.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint

namespace Layered.Check

variable {K Q V : Type} [DecidableEq Q]

/-- Rust equality that agrees with Lean equality. -/
def LawfulEq {T : Type} [DecidableEq T] (E : core.cmp.Eq T) : Prop :=
  ∀ a b, E.partialEqInst.eq a b = Result.ok (decide (a = b))

theorem search_find {B : core.borrow.Borrow K Q} {f : K → Q} (hB : ∀ x, B.borrow x = Result.ok (f x))
    {E : core.cmp.Eq Q} (hE : LawfulEq E) (q : Q) :
    ∀ l : List (K × V), FiniteMap.search B E q l = Result.ok (l.find? (fun p => decide (f p.1 = q)))
  | [] => rfl
  | p :: ps => by
    simp only [FiniteMap.search, hB, hE (f p.1) q, bind_ok, List.find?_cons]
    by_cases h : f p.1 = q
    · simp [h]
    · simp [h, search_find hB hE q ps]

private theorem find_put (f : K → Q) (m : FiniteMap K V) (k : K) (q : Q) (v : V) :
    (m.put k v).entries.find? (fun p => decide (f p.1 = q)) =
      if q = f k then some (k, v) else m.entries.find? (fun p => decide (f p.1 = q)) := by
  simp only [FiniteMap.put, FiniteMap.erase, List.find?_cons]
  by_cases h : q = f k
  · subst h; simp
  · have hkq : ¬ f k = q := fun e => h e.symm
    simp only [hkq, decide_false, h, ↓reduceIte]
    rw [List.find?_filter]
    congr 1
    funext p
    by_cases hp : f p.1 = q
    · have : p.1 ≠ k := fun e => hkq (e ▸ hp)
      simp [hp, this]
    · simp [hp]

private theorem find_erase (f : K → Q) (m : FiniteMap K V) (k : K) (q : Q) (hq : q ≠ f k) :
    (m.erase k).entries.find? (fun p => decide (f p.1 = q)) =
      m.entries.find? (fun p => decide (f p.1 = q)) := by
  simp only [FiniteMap.erase]
  rw [List.find?_filter]
  congr 1
  funext p
  by_cases hp : f p.1 = q
  · have : p.1 ≠ k := fun e => hq (e ▸ hp).symm
    simp [hp, this]
  · simp [hp]

section
variable {S A Hs : Type} (build : core.hash.BuildHasher S Hs)

theorem hashmap_get (E : core.cmp.Eq K) (H : core.hash.Hash K) {B : core.borrow.Borrow K Q} {f : K → Q}
    (hB : ∀ x, B.borrow x = Result.ok (f x)) (H1 : core.hash.Hash Q) {E1 : core.cmp.Eq Q} (hE : LawfulEq E1)
    (m : std.collections.hash.map.HashMap K V S A) (q : Q) :
    std.collections.hash.map.HashMap.get E H build B H1 E1 m q =
      Result.ok ((m.contents.entries.find? (fun p => decide (f p.1 = q))).map Prod.snd) := by
  simp only [std.collections.hash.map.HashMap.get, search_find hB hE, bind_ok]

theorem hashset_contains (E : core.cmp.Eq K) (H : core.hash.Hash K) {B : core.borrow.Borrow K Q}
    {f : K → Q} (hB : ∀ x, B.borrow x = Result.ok (f x)) (H1 : core.hash.Hash Q) {E1 : core.cmp.Eq Q}
    (hE : LawfulEq E1) (st : std.collections.hash.set.HashSet K S A) (q : Q) :
    std.collections.hash.set.HashSet.contains E H build B H1 E1 st q =
      Result.ok ((st.map.contents.entries.find? (fun p => decide (f p.1 = q))).isSome) := by
  simp only [std.collections.hash.set.HashSet.contains, search_find hB hE, bind_ok]

theorem hashmap_insert [DecidableEq K] (E : core.cmp.Eq K) (H : core.hash.Hash K) (hE : LawfulEq E)
    {m m' : std.collections.hash.map.HashMap K V S A} {k : K} {v : V}
    {old : Option V} (h : std.collections.hash.map.HashMap.insert E H build m k v = Result.ok (old, m')) :
    m'.contents = m.contents.put k v := by
  unfold std.collections.hash.map.HashMap.insert at h
  rw [search_find (B := ⟨fun k => Result.ok k⟩) (f := id) (fun _ => rfl) hE] at h
  simp only [bind_ok] at h
  generalize hf : List.find? (fun p => decide (id p.1 = k)) m.contents.entries = fo at h
  have hkey : ∀ p, fo = some p → p.1 = k := fun p hp => by
    subst hf; simpa using List.find?_some hp
  obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
  cases (Prod.mk.inj (Result.ok_injective h)).2
  have hput : ∀ key, KernelModel.withContents m (m.contents.put key v) = Result.ok m' →
      m'.contents = m.contents.put key v := by
    intro key hw
    unfold KernelModel.withContents at hw
    by_cases hc : (m.contents.put key v).entries.length ≤ Usize.max
    · simp only [hc, ↓reduceDIte] at hw; cases Result.ok_injective hw; rfl
    · simp only [hc, ↓reduceDIte] at hw; simp at hw
  cases fo with
  | none => exact hput _ hm1
  | some p =>
    have e := hput _ hm1
    simp only at e
    rw [e, hkey p rfl]

theorem hashset_remove [DecidableEq K] (E : core.cmp.Eq K) (H : core.hash.Hash K) (hE : LawfulEq E) (f : K → Q)
    {st st' : std.collections.hash.set.HashSet K S A} {k : K} {b : Bool}
    (h : std.collections.hash.set.HashSet.remove E H build (core.borrow.Borrow.Blanket K) H E st k = Result.ok (b, st'))
    (q : Q) (hq : q ≠ f k) :
    st'.map.contents.entries.find? (fun p => decide (f p.1 = q)) =
      st.map.contents.entries.find? (fun p => decide (f p.1 = q)) := by
  unfold std.collections.hash.set.HashSet.remove std.collections.hash.map.HashMap.remove at h
  rw [search_find (B := core.borrow.Borrow.Blanket K) (f := id) (fun _ => rfl) hE] at h
  simp only [bind_ok] at h
  split at h
  · simp only [bind_ok] at h
    cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
  · rename_i k' v' hfound
    simp only [bind_ok] at h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    have hk' : k' = k := by simpa using List.find?_some hfound
    subst hk'
    exact find_erase f _ _ q hq

end

/-- The probe loop of a flat map lookup reads only the flat table, not the map it is threaded with. -/
theorem get_base_loop_irrel {K V Q : Type} (H : core.hash.Hash K) (E : core.cmp.Eq Q)
    (B : core.borrow.Borrow K Q) (P : storage.PageRecord (K × V)) (key : Q)
    (val : alloc.sync.Arc (storage.FlatMap K V)) (slots : Slice U64) (hash : U32)
    (bb : storage.Base (K × V)) (sl : storage.packed.HashSlots) :
    ∀ (n : Nat) (s remaining : Usize), remaining.val = n → ∀ m1 m2 : storage.Map K V,
      storage.Map.get_base_loop H E B P m1 key val slots hash s remaining bb sl =
      storage.Map.get_base_loop H E B P m2 key val slots hash s remaining bb sl := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s remaining hn m1 m2
    rw [storage.Map.get_base_loop.eq_1, storage.Map.get_base_loop.eq_1]
    by_cases positive : remaining > 0#usize
    · have hpos : (1#usize).val ≤ remaining.val := by
        change 0 < remaining.val at positive
        change 1 ≤ remaining.val
        omega
      have step (slot : Usize) :
          storage.Map.get_base_loop H E B P m1 key val slots hash slot
              (remaining.wrapping_sub 1#usize) bb sl =
          storage.Map.get_base_loop H E B P m2 key val slots hash slot
              (remaining.wrapping_sub 1#usize) bb sl := by
        apply ih _ _ _ _ rfl
        have sub := Leap.Refinement.Models.uscalar_wrapping_sub_val remaining 1#usize hpos
        change (UScalar.wrapping_sub remaining 1#usize).val < n
        rw [sub]
        change remaining.val - 1 < n
        change 1 ≤ remaining.val at hpos
        omega
      simp only [positive, ↓reduceIte]
      congr 1
      funext entry
      by_cases empty : entry = 0#u64
      · simp only [empty, ↓reduceIte, bind_ok]
      · simp only [empty, ↓reduceIte, lift, bind_ok]
        by_cases hit : UScalar.cast .U32 (UScalar.wrapping_shr_IScalar entry 32#i32) = hash
        · simp only [hit, ↓reduceIte]
          generalize (do
            let id ← core.option.Option.expect (U32.checked_sub (UScalar.cast .U32 entry) 1#u32)
              (toStr "invalid flat slot")
            let (k, v) ← storage.Base.Insts.CoreOpsIndexIndexUsizeT.index P val.deref.entries
              (UScalar.cast .Usize id)
            let t ← B.borrow k
            let eq ← core.cmp.impls.PartialEqShared.eq E.partialEqInst t key
            if eq then .ok (.inr (some v)) else .ok (.inl ()) :
              Result (Unit ⊕ Option V)) = found
          simp only [Aeneas.Std.bind_assoc]
          congr 1
          funext out
          cases out with
          | inl _ =>
            simp only [bind_ok]
            exact step _
          | inr _ => rfl
        · simp only [hit, ↓reduceIte, bind_ok]
          exact step _
    · simp only [positive, ↓reduceIte]

/-- A flat map lookup reads only the map's flat table. -/
theorem get_base_flat {K V Q : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K) (S : storage.StableHash K)
    (H1 : core.hash.Hash Q) (E1 : core.cmp.Eq Q) (S1 : storage.StableHash Q) (B : core.borrow.Borrow K Q)
    (P : storage.PageRecord (K × V)) {m m' : storage.Map K V} (hf : m'.flat = m.flat) (q : Q) :
    storage.Map.get_base H E S H1 E1 S1 B P m' q = storage.Map.get_base H E S H1 E1 S1 B P m q := by
  unfold storage.Map.get_base
  rw [hf]
  cases m.flat with
  | none => simp only [core.option.Option.as_ref, bind_ok]
  | some flat =>
    cases hk : flat.lookup with
    | MappedDense _ => simp only [lift, alloc.sync.Arc.deref, bind_ok, core.option.Option.as_ref, hk]
    | MappedHash _ =>
      simp only [lift, alloc.sync.Arc.deref, bind_ok, core.option.Option.as_ref, hk]
      simp only [get_base_loop_irrel H E1 B P q _ _ _ _ _ _ _ _ rfl m' m]

section
variable (H : core.hash.Hash K) (E : core.cmp.Eq K) (S : storage.StableHash K) (H1 : core.hash.Hash Q)
  (E1 : core.cmp.Eq Q) (S1 : storage.StableHash Q) {B : core.borrow.Borrow K Q} {f : K → Q}
  (P : storage.PageRecord (K × V))

theorem map_get_congr (hB : ∀ x, B.borrow x = Result.ok (f x)) (hE1 : LawfulEq E1)
    {m m' : storage.Map K V} (q : Q)
    (hl : m'.«local».contents.entries.find? (fun p => decide (f p.1 = q)) =
      m.«local».contents.entries.find? (fun p => decide (f p.1 = q)))
    (hr : m'.removed.map.contents.entries.find? (fun p => decide (f p.1 = q)) =
      m.removed.map.contents.entries.find? (fun p => decide (f p.1 = q)))
    (hf : m'.flat = m.flat) :
    storage.Map.get H E S H1 E1 S1 B P m' q = storage.Map.get H E S H1 E1 S1 B P m q := by
  unfold storage.Map.get
  rw [hashmap_get _ E H hB H1 hE1, hashmap_get _ E H hB H1 hE1, hl, bind_ok, bind_ok, hf,
    hashset_contains _ E H hB H1 hE1, hashset_contains _ E H hB H1 hE1, hr, get_base_flat H E S H1 E1 S1 _ P hf q]
private theorem map_get_local (hB : ∀ x, B.borrow x = Result.ok (f x)) (hE1 : LawfulEq E1)
    {m : storage.Map K V} {k : K} {v : V}
    (hl : m.«local».contents.entries.find? (fun p => decide (f p.1 = f k)) = some (k, v)) :
    storage.Map.get H E S H1 E1 S1 B P m (f k) = Result.ok (some v) := by
  unfold storage.Map.get
  rw [hashmap_get _ E H hB H1 hE1, hl, bind_ok]
  rfl

/-- A lookup after `Map::insert` returns the inserted value at its key and the earlier lookup
elsewhere. -/
theorem map_get_insert [DecidableEq K] (C : core.clone.Clone K) (hE : LawfulEq E) (hB : ∀ x, B.borrow x = Result.ok (f x))
    (hE1 : LawfulEq E1) {m m' : storage.Map K V} {k : K} {v : V}
    (h : storage.Map.insert H E S C P m k v = Result.ok m') (q : Q) :
    storage.Map.get H E S H1 E1 S1 B P m' q =
      if q = f k then Result.ok (some v) else storage.Map.get H E S H1 E1 S1 B P m q := by
  have finish : ∀ m'' : storage.Map K V, m''.«local».contents = m.«local».contents.put k v →
      (∀ q, q ≠ f k → m''.removed.map.contents.entries.find? (fun p => decide (f p.1 = q)) =
        m.removed.map.contents.entries.find? (fun p => decide (f p.1 = q))) →
      m''.flat = m.flat →
      storage.Map.get H E S H1 E1 S1 B P m'' q =
        if q = f k then Result.ok (some v) else storage.Map.get H E S H1 E1 S1 B P m q := by
    intro m'' hl hr hf
    by_cases hq : q = f k
    · subst hq
      simp only [↓reduceIte]
      exact map_get_local H E S H1 E1 S1 P hB hE1 (by rw [hl, find_put]; simp)
    · simp only [hq, ↓reduceIte]
      exact map_get_congr H E S H1 E1 S1 P hB hE1 q (by rw [hl, find_put]; simp [hq]) (hr q hq) hf
  unfold storage.Map.insert at h
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  have branchB : sm = Sum.inl () → storage.Map.get H E S H1 E1 S1 B P m' q =
      if q = f k then Result.ok (some v) else storage.Map.get H E S H1 E1 S1 B P m q := by
    intro hs
    subst hs
    simp only at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    obtain ⟨uk, huk, h⟩ := bind_eq_ok h
    obtain ⟨⟨removed, hs⟩, hrem, h⟩ := bind_eq_ok h
    obtain ⟨⟨old, hm⟩, hins, h⟩ := bind_eq_ok h
    have hl := hashmap_insert _ E H hE hins
    have hr := fun q hq => hashset_remove _ E H hE f hrem q hq
    cases uk with
    | none =>
      cases Result.ok_injective h
      exact finish _ hl hr rfl
    | some key1 =>
      obtain ⟨⟨o1, back⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨mu, back2⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨vv, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact finish _ hl hr rfl
  cases hflat : m.flat with
  | some fl =>
    simp only [hflat, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hsm
    exact branchB (Result.ok_injective hsm).symm
  | none =>
    cases hundo : m.undo with
    | some u =>
      simp only [hflat, hundo, core.option.Option.is_none, Option.isNone_some, Option.isNone_none,
        Bool.false_eq_true, ↓reduceIte] at hsm
      exact branchB (Result.ok_injective hsm).symm
    | none =>
      simp only [hflat, hundo, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at hsm
      obtain ⟨⟨old, hm⟩, hins, hsm⟩ := bind_eq_ok hsm
      cases Result.ok_injective hsm
      cases Result.ok_injective h
      exact finish _ (hashmap_insert _ E H hE hins) (fun _ _ => rfl) hflat.symm
/-- `Map::entry` at a key it lacks, followed by `VacantEntry::with_key` and `VacantEntry::insert`
(`storage.rs:300-360`): the committed map answers the inserted value at the key and the earlier lookup
everywhere else, and the key the entry reports is the key looked up. -/
theorem map_get_entry_vacant [DecidableEq K] (C : core.clone.Clone K) (CV : core.clone.Clone V)
    (hC : ∀ x, C.clone x = Result.ok x) (hE : LawfulEq E) (hB : ∀ x, B.borrow x = Result.ok (f x)) (hE1 : LawfulEq E1)
    {m : storage.Map K V} {k kk : K} {v : V} {ve ve1 ve2 : storage.VacantEntry K V}
    {back : storage.Entry K V → storage.Map K V} {wkb : storage.VacantEntry K V → storage.VacantEntry K V}
    (he : storage.Map.entry H E S C CV P m k = Result.ok (.Vacant ve, back))
    (hwk : storage.VacantEntry.with_key H E S C ve = Result.ok ((kk, ve1), wkb))
    (hins : storage.VacantEntry.insert H E S C P ve1 v = Result.ok ve2) :
    kk = k ∧ ∀ q, storage.Map.get H E S H1 E1 S1 B P (back (.Vacant (wkb ve2))) q =
      if q = f k then Result.ok (some v) else storage.Map.get H E S H1 E1 S1 B P m q := by
  have hover : storage.Map.overlay_entry H E S C CV P m k = Result.ok (.Vacant ve, back) →
      kk = k ∧ ∀ q, storage.Map.get H E S H1 E1 S1 B P (back (.Vacant (wkb ve2))) q =
        if q = f k then Result.ok (some v) else storage.Map.get H E S H1 E1 S1 B P m q := by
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
      obtain ⟨t, ht, hwk⟩ := bind_eq_ok hwk
      rw [hC] at ht
      cases Result.ok_injective ht
      obtain ⟨hk1, hw1⟩ := Prod.mk.inj (Result.ok_injective hwk)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk1
      subst hw1
      unfold storage.VacantEntry.insert at hins
      obtain ⟨map1, hmi, hins⟩ := bind_eq_ok hins
      cases Result.ok_injective hins
      exact ⟨rfl, fun q => map_get_insert H E S H1 E1 S1 P C hE hB hE1 hmi q⟩
  unfold storage.Map.entry at he
  dsimp only at he
  split at he
  · split at he
    · unfold storage.Map.local_entry at he
      obtain ⟨⟨e, eb⟩, hent, he⟩ := bind_eq_ok he
      cases e with
      | Occupied o =>
        obtain ⟨_, _, he⟩ := bind_eq_ok he
        obtain ⟨_, _, he⟩ := bind_eq_ok he
        cases (Prod.mk.inj (Result.ok_injective he)).1
      | Vacant ent =>
        obtain ⟨hv, hb⟩ := Prod.mk.inj (Result.ok_injective he)
        cases hv
        subst hb
        unfold std.collections.hash.map.HashMap.entry at hent
        obtain ⟨found, hf, hent⟩ := bind_eq_ok hent
        rw [search_find (B := ⟨fun k => Result.ok k⟩) (f := id) (fun _ => rfl) hE] at hf
        cases found with
        | some p => cases (Prod.mk.inj (Result.ok_injective hent)).1
        | none =>
          by_cases hsz : m.«local».contents.entries.length + 1 ≤ Usize.max
          · simp only [hsz, ↓reduceDIte] at hent
            obtain ⟨he1, he2⟩ := Prod.mk.inj (Result.ok_injective hent)
            cases he1
            subst he2
            unfold storage.VacantEntry.with_key at hwk
            obtain ⟨t, ht, hwk⟩ := bind_eq_ok hwk
            simp only [std.collections.hash.map.VacantEntry.key] at ht
            cases Result.ok_injective ht
            obtain ⟨c, hc, hwk⟩ := bind_eq_ok hwk
            rw [hC] at hc
            cases Result.ok_injective hc
            obtain ⟨hk1, hw1⟩ := Prod.mk.inj (Result.ok_injective hwk)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk1
            subst hw1
            unfold storage.VacantEntry.insert at hins
            simp only [std.collections.hash.map.VacantEntry.insert, bind_ok] at hins
            cases Result.ok_injective hins
            refine ⟨rfl, fun q => ?_⟩
            by_cases hq : q = f k
            · subst hq
              simp only [↓reduceIte]
              exact map_get_local H E S H1 E1 S1 P hB hE1 (by simp only [find_put]; simp)
            · simp only [hq, ↓reduceIte]
              exact map_get_congr H E S H1 E1 S1 P hB hE1 q (by simp only [find_put]; simp [hq]) rfl rfl
          · simp only [hsz, ↓reduceDIte] at hent
            simp at hent
    · exact hover he
  · exact hover he
/-- `Map::entry` at a key it holds: committing the entry back leaves every lookup as it was. -/
theorem map_get_entry_occupied [DecidableEq K] (C : core.clone.Clone K) (CV : core.clone.Clone V)
    (hE : LawfulEq E) (hB : ∀ x, B.borrow x = Result.ok (f x)) (hE1 : LawfulEq E1)
    {m : storage.Map K V} {k : K} {t : V} {back : storage.Entry K V → storage.Map K V}
    (he : storage.Map.entry H E S C CV P m k = Result.ok (.Occupied t, back)) (e : storage.Entry K V) (q : Q) :
    storage.Map.get H E S H1 E1 S1 B P (back e) q = storage.Map.get H E S H1 E1 S1 B P m q := by
  have hover : storage.Map.overlay_entry H E S C CV P m k = Result.ok (.Occupied t, back) →
      storage.Map.get H E S H1 E1 S1 B P (back e) q = storage.Map.get H E S H1 E1 S1 B P m q := by
    intro hov
    unfold storage.Map.overlay_entry at hov
    obtain ⟨o, -, hov⟩ := bind_eq_ok hov
    cases o with
    | none => cases (Prod.mk.inj (Result.ok_injective hov)).1
    | some x =>
      obtain ⟨_, _, hov⟩ := bind_eq_ok hov
      obtain ⟨-, hb⟩ := Prod.mk.inj (Result.ok_injective hov)
      subst hb
      rfl
  unfold storage.Map.entry at he
  dsimp only at he
  split at he
  · split at he
    · unfold storage.Map.local_entry at he
      obtain ⟨⟨en, eb⟩, hent, he⟩ := bind_eq_ok he
      cases en with
      | Vacant ent => cases (Prod.mk.inj (Result.ok_injective he)).1
      | Occupied o =>
        obtain ⟨_, _, he⟩ := bind_eq_ok he
        obtain ⟨_, _, he⟩ := bind_eq_ok he
        obtain ⟨-, hb⟩ := Prod.mk.inj (Result.ok_injective he)
        subst hb
        unfold std.collections.hash.map.HashMap.entry at hent
        obtain ⟨found, hf, hent⟩ := bind_eq_ok hent
        rw [search_find (B := ⟨fun k => Result.ok k⟩) (f := id) (fun _ => rfl) hE] at hf
        cases found with
        | none =>
          by_cases hsz : m.«local».contents.entries.length + 1 ≤ Usize.max
          · simp only [hsz, ↓reduceDIte] at hent
            cases (Prod.mk.inj (Result.ok_injective hent)).1
          · simp only [hsz, ↓reduceDIte] at hent
            simp at hent
        | some p =>
          obtain ⟨he1, he2⟩ := Prod.mk.inj (Result.ok_injective hent)
          cases he1
          subst he2
          have hfind := Result.ok_injective hf
          have hmem : p ∈ m.«local».contents.entries := List.mem_of_find?_eq_some hfind
          have hkey : p.1 = k := by simpa using List.find?_some hfind
          have hsame : (KernelModel.updateValue m.«local».contents p.1 p.2).entries = m.«local».contents.entries := by
            unfold KernelModel.updateValue
            simp only
            conv_rhs => rw [← List.map_id m.«local».contents.entries]
            refine List.map_congr_left fun x hx => ?_
            by_cases hx1 : x.1 = p.1
            · simp only [hx1, ↓reduceIte, id]
              have hu := m.«local».contents.unique
              have : x = p := by
                rw [List.nodup_iff_injective_get] at hu
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
                obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hmem
                have hij : i = j := by
                  have := @hu ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simp [hx1, ← hpj])
                  simpa using congrArg Fin.val this
                subst hij; exact hpj.symm ▸ rfl
              rw [this]
            · simp [hx1]
          exact map_get_congr H E S H1 E1 S1 P hB hE1 q (by simp only; rw [hsame]) rfl rfl
    · exact hover he
  · exact hover he
/-- `Map::entry` reports a vacant entry only at a key the map does not hold. -/
theorem map_get_entry_vacant_none [DecidableEq K] (C : core.clone.Clone K) (CV : core.clone.Clone V) (hE : LawfulEq E)
    {m : storage.Map K V} {k : K} {ve : storage.VacantEntry K V} {back : storage.Entry K V → storage.Map K V}
    (he : storage.Map.entry H E S C CV P m k = Result.ok (.Vacant ve, back)) :
    storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) P m k = Result.ok none := by
  have hover : storage.Map.overlay_entry H E S C CV P m k = Result.ok (.Vacant ve, back) →
      storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) P m k = Result.ok none := by
    intro hov
    unfold storage.Map.overlay_entry at hov
    obtain ⟨o, ho, hov⟩ := bind_eq_ok hov
    cases o with
    | none => exact ho
    | some x =>
      obtain ⟨_, _, hov⟩ := bind_eq_ok hov
      cases (Prod.mk.inj (Result.ok_injective hov)).1
  unfold storage.Map.entry at he
  dsimp only at he
  split at he
  · rename_i hfl
    split at he
    · unfold storage.Map.local_entry at he
      obtain ⟨⟨en, eb⟩, hent, he⟩ := bind_eq_ok he
      cases en with
      | Occupied o =>
        obtain ⟨_, _, he⟩ := bind_eq_ok he
        obtain ⟨_, _, he⟩ := bind_eq_ok he
        cases (Prod.mk.inj (Result.ok_injective he)).1
      | Vacant ent =>
        unfold std.collections.hash.map.HashMap.entry at hent
        obtain ⟨found, hf, hent⟩ := bind_eq_ok hent
        rw [search_find (B := ⟨fun k => Result.ok k⟩) (f := id) (fun _ => rfl) hE] at hf
        cases found with
        | some p => cases (Prod.mk.inj (Result.ok_injective hent)).1
        | none =>
          unfold storage.Map.get
          rw [hashmap_get _ E H (f := id) (fun _ => rfl) H hE, Result.ok_injective hf, bind_ok]
          simp only [Option.map_none]
          simp only [core.option.Option.is_none] at hfl
          simp [core.option.Option.is_none, hfl]
    · exact hover he
  · exact hover he
private theorem updateValue_found_eq {K V : Type} {m : KernelModel.FiniteMap K V} {p : K × V}
    (hmem : p ∈ m.entries) : KernelModel.updateValue m p.1 p.2 = m := by
  have hsame : (KernelModel.updateValue m p.1 p.2).entries = m.entries := by
    unfold KernelModel.updateValue
    simp only
    conv_rhs => rw [← List.map_id m.entries]
    refine List.map_congr_left fun x hx => ?_
    by_cases hx1 : x.1 = p.1
    · simp only [hx1, ↓reduceIte, id]
      have hu := m.unique
      have : x = p := by
        rw [List.nodup_iff_injective_get] at hu
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hmem
        have hij : i = j := by
          have := @hu ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simp [hx1, ← hpj])
          simpa using congrArg Fin.val this
        subst hij; exact hpj.symm ▸ rfl
      rw [this]
    · simp [hx1]
  generalize KernelModel.updateValue m p.1 p.2 = U at hsame ⊢
  obtain ⟨es, u⟩ := U
  obtain ⟨es', u'⟩ := m
  simp only at hsame
  subst hsame
  rfl

/-- `Map::insert_if_absent` (`storage.rs`): when it inserts, the key was absent and a lookup returns the
inserted value at the key and the earlier lookup elsewhere; when it does not, the map is unchanged and
already holds the key. -/
theorem map_get_insert_if_absent [DecidableEq K] (C : core.clone.Clone K) (hE : LawfulEq E)
    (hB : ∀ x, B.borrow x = Result.ok (f x)) (hE1 : LawfulEq E1) {m m' : storage.Map K V} {k : K} {v : V}
    {b : Bool} (h : storage.Map.insert_if_absent H E S C P m k v = Result.ok (b, m')) :
    (b = true → storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) P m k = Result.ok none ∧
      ∀ q : Q, storage.Map.get H E S H1 E1 S1 B P m' q =
        if q = f k then Result.ok (some v) else storage.Map.get H E S H1 E1 S1 B P m q) ∧
    (b = false → m' = m ∧
      ∃ w, storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) P m k = Result.ok (some w)) := by
  have localRead (map : storage.Map K V) (flat : map.flat = none) (q : K) :
      storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) P map q =
        .ok ((map.local.contents.entries.find? (fun p => decide (p.1 = q))).map Prod.snd) := by
    unfold storage.Map.get
    rw [hashmap_get _ E H (B := core.borrow.Borrow.Blanket K) (f := id) (fun _ => rfl) H hE,
      bind_ok]
    simp only [id_eq]
    split <;> simp_all only [core.option.Option.is_none, Option.isNone, ↓reduceIte]
  unfold storage.Map.insert_if_absent at h
  obtain ⟨step, selected, h⟩ := bind_eq_ok h
  cases step with
  | inl _ =>
    obtain ⟨present, read, h⟩ := bind_eq_ok h
    unfold storage.Map.contains_key at read
    obtain ⟨prior, priorRead, read⟩ := bind_eq_ok read
    have presentEq : prior.isSome = present := Result.ok_injective read
    cases prior with
    | none =>
      subst present
      simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨written, ins, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨fun _ => ⟨priorRead, map_get_insert H E S H1 E1 S1 P C hE hB hE1 ins⟩, by simp⟩
    | some old =>
      subst present
      simp only [Option.isSome, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨by simp, fun _ => ⟨rfl, old, priorRead⟩⟩
  | inr out =>
    obtain ⟨rfl⟩ := Result.ok_injective h
    cases flat : m.flat
    · cases undo : m.undo
      · simp only [flat, undo, core.option.Option.is_none] at selected
        obtain ⟨⟨entry, back⟩, got, selected⟩ := bind_eq_ok selected
        unfold std.collections.hash.map.HashMap.entry at got
        rw [search_find (B := ⟨fun k => .ok k⟩) (f := id) (fun _ => rfl) hE, bind_ok] at got
        split at got
        · rename_i stored old hf
          simp only [id_eq] at hf
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective got)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective selected))
          have atKey := List.mem_of_find?_eq_some hf
          have same : (KernelModel.updateValue m.local.contents stored old).entries =
              m.local.contents.entries := by
            unfold KernelModel.updateValue
            simp only
            conv_rhs => rw [← List.map_id m.local.contents.entries]
            apply List.map_congr_left
            intro x mem
            by_cases keyEq : x.1 = stored
            · have eq : x = (stored, old) := by
                have unique := m.local.contents.unique
                rw [List.nodup_iff_injective_get] at unique
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
                obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem atKey
                have ij := @unique ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩
                  (by simpa [hjv] using keyEq)
                have := congrArg Fin.val ij
                simp only at this
                subst j
                exact hjv
              simp [eq]
            · simp [keyEq]
          have mapExt (a b : KernelModel.FiniteMap K V) (eq : a.entries = b.entries) : a = b := by
            cases a
            cases b
            cases eq
            rfl
          have hashExt (a b : std.collections.hash.map.HashMap K V
              rustc_hash.FxBuildHasher alloc.alloc.Global) (eq : a.contents = b.contents) : a = b := by
            cases a
            cases b
            cases eq
            rfl
          have eq : (⟨KernelModel.updateValue m.local.contents stored old, by
              simpa [KernelModel.updateValue] using m.local.sizeBound⟩ :
              std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global) = m.local :=
            hashExt _ _ (mapExt _ _ same)
          refine ⟨by simp, fun _ => ⟨?_, old, ?_⟩⟩
          · dsimp only
            rw [eq, ← flat, ← undo]
          · rw [localRead m flat, hf]
            rfl
        · rename_i hf
          simp only [id_eq] at hf
          split at got
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective got)
            unfold std.collections.hash.map.VacantEntry.insert at selected
            simp only [bind_ok] at selected
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective selected))
            refine ⟨fun _ => ⟨by rw [localRead m flat, hf]; rfl, ?_⟩, by simp⟩
            intro q
            have read : (m.local.contents.put k v).entries.find? (fun p => decide (f p.1 = q)) =
                if q = f k then some (k, v) else m.local.contents.entries.find? (fun p => decide (f p.1 = q)) :=
              find_put _ _ _ _ _
            by_cases hit : q = f k
            · simp only [hit, ↓reduceIte] at read ⊢
              apply map_get_local H E S H1 E1 S1 P hB hE1
              exact read
            · simp only [hit, ↓reduceIte] at read ⊢
              exact map_get_congr H E S H1 E1 S1 P hB hE1 q read rfl flat.symm
          · simp at got
      · simp only [flat, undo, core.option.Option.is_none] at selected
        cases Result.ok_injective selected
    · simp only [flat, core.option.Option.is_none] at selected
      cases Result.ok_injective selected

/-- `Map::entry` reports an occupied entry with the value the map holds at the key. -/
theorem map_get_entry_occupied_val [DecidableEq K] (C : core.clone.Clone K) (CV : core.clone.Clone V)
    (hCV : ∀ x, CV.clone x = Result.ok x) (hE : LawfulEq E)
    {m : storage.Map K V} {k : K} {t : V} {back : storage.Entry K V → storage.Map K V}
    (he : storage.Map.entry H E S C CV P m k = Result.ok (.Occupied t, back)) :
    storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) P m k = Result.ok (some t) := by
  have hover : storage.Map.overlay_entry H E S C CV P m k = Result.ok (.Occupied t, back) →
      storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) P m k = Result.ok (some t) := by
    intro hov
    unfold storage.Map.overlay_entry at hov
    obtain ⟨o, ho, hov⟩ := bind_eq_ok hov
    cases o with
    | none => cases (Prod.mk.inj (Result.ok_injective hov)).1
    | some x =>
      obtain ⟨x', hx', hov⟩ := bind_eq_ok hov
      rw [hCV] at hx'
      cases Result.ok_injective hx'
      obtain ⟨hv, -⟩ := Prod.mk.inj (Result.ok_injective hov)
      cases hv
      exact ho
  unfold storage.Map.entry at he
  dsimp only at he
  split at he
  · split at he
    · unfold storage.Map.local_entry at he
      obtain ⟨⟨en, eb⟩, hent, he⟩ := bind_eq_ok he
      cases en with
      | Vacant ent => cases (Prod.mk.inj (Result.ok_injective he)).1
      | Occupied o =>
        obtain ⟨t0, ht0, he⟩ := bind_eq_ok he
        obtain ⟨t1, ht1, he⟩ := bind_eq_ok he
        obtain ⟨hv, -⟩ := Prod.mk.inj (Result.ok_injective he)
        cases hv
        simp only [std.collections.hash.map.OccupiedEntry.get] at ht0
        cases Result.ok_injective ht0
        rw [hCV] at ht1
        cases Result.ok_injective ht1
        unfold std.collections.hash.map.HashMap.entry at hent
        obtain ⟨found, hf, hent⟩ := bind_eq_ok hent
        rw [search_find (B := ⟨fun k => Result.ok k⟩) (f := id) (fun _ => rfl) hE] at hf
        cases found with
        | none =>
          by_cases hsz : m.«local».contents.entries.length + 1 ≤ Usize.max
          · simp only [hsz, ↓reduceDIte] at hent
            cases (Prod.mk.inj (Result.ok_injective hent)).1
          · simp only [hsz, ↓reduceDIte] at hent
            simp at hent
        | some p =>
          obtain ⟨he1, -⟩ := Prod.mk.inj (Result.ok_injective hent)
          cases he1
          unfold storage.Map.get
          rw [hashmap_get _ E H (f := id) (fun _ => rfl) H hE, Result.ok_injective hf, bind_ok]
          rfl
    · exact hover he
  · exact hover he
end


/-- Membership in a hash set. -/
def SetMem {K S A : Type} (st : std.collections.hash.set.HashSet K S A) (k : K) : Prop :=
  k ∈ st.map.contents.entries.map Prod.fst

theorem withContents_ok {K V S A : Type} {m m' : std.collections.hash.map.HashMap K V S A}
    {c : KernelModel.FiniteMap K V} (h : KernelModel.withContents m c = Result.ok m') : m'.contents = c := by
  unfold KernelModel.withContents at h
  split at h
  · cases Result.ok_injective h; rfl
  · simp at h

theorem put_mem {K V : Type} (m : KernelModel.FiniteMap K V) (k q : K) (v : V) :
    q ∈ (m.put k v).entries.map Prod.fst ↔ q = k ∨ q ∈ m.entries.map Prod.fst := by
  simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, List.map_cons, List.mem_cons,
    List.mem_map, List.mem_filter]
  constructor
  · rintro (rfl | ⟨p, ⟨hp, _⟩, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨p, hp, rfl⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact .inl rfl
    · by_cases hpk : p.1 = k
      · exact .inl hpk
      · exact .inr ⟨p, ⟨hp, by simpa using hpk⟩, rfl⟩

/-- Inserting into a hash set reports whether the key was absent, and adds it. -/
theorem hashset_insert_mem {K S A Hs : Type} [DecidableEq K] (E : core.cmp.Eq K) (H : core.hash.Hash K)
    (build : core.hash.BuildHasher S Hs) (hE : LawfulEq E)
    {seen seen' : std.collections.hash.set.HashSet K S A} {k : K} {b : Bool}
    (h : std.collections.hash.set.HashSet.insert E H build seen k = Result.ok (b, seen')) :
    (b = true → ¬ SetMem seen k) ∧ (b = false → SetMem seen k) ∧
      ∀ q, SetMem seen' q ↔ q = k ∨ SetMem seen q := by
  unfold std.collections.hash.set.HashSet.insert std.collections.hash.map.HashMap.insert at h
  rw [search_find (B := ⟨fun k => Result.ok k⟩) (f := id) (fun _ => rfl) hE] at h
  have hmem : SetMem seen k ↔
      (List.find? (fun p => decide (id p.1 = k)) seen.map.contents.entries).isSome := by
    simp [SetMem, List.find?_isSome]
  generalize hf : List.find? (fun p => decide (id p.1 = k)) seen.map.contents.entries = fo at h hmem
  obtain ⟨⟨old, m1⟩, hm1, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  simp only [bind_ok] at hm1
  obtain ⟨m2, hw, hm1⟩ := bind_eq_ok hm1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hm1)
  have hc := withContents_ok hw
  cases fo with
  | none =>
    refine ⟨fun _ hk => by simpa using hmem.mp hk, fun hb => by simp at hb, fun q => ?_⟩
    simp only [SetMem, hc]
    exact put_mem _ _ _ _
  | some p =>
    have hp : p.1 = k := by simpa using List.find?_some hf
    refine ⟨fun hb => by simp at hb, fun _ => hmem.mpr rfl, fun q => ?_⟩
    simp only [SetMem, hc, hp]
    exact put_mem _ _ _ _

/-- The name map's `contains_key` on a shared text (`record_new_name`, through the `Arc<str>` key
instances) answers whether `nameGet`'s lookup of that text (through the `str` borrow) finds a name. -/
private theorem arcStr_stableHash :
    (alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash : storage.StableHash Str) =
      Str.Insts.Leap_kernelStorageStableHash := by
  unfold alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash Str.Insts.Leap_kernelStorageStableHash
  congr 1
  funext x
  simp [alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash.stable_hash, lift, alloc.sync.Arc.deref]

private theorem map_get_stableHash_congr {K V Q : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K)
    (S : storage.StableHash K) (H1 : core.hash.Hash Q) (E1 : core.cmp.Eq Q) {S1 S1' : storage.StableHash Q}
    (B : core.borrow.Borrow K Q) (P : storage.PageRecord (K × V)) (m : storage.Map K V) (q : Q) (hS : S1 = S1') :
    storage.Map.get H E S H1 E1 S1 B P m q = storage.Map.get H E S H1 E1 S1' B P m q := by
  subst hS
  rfl

theorem name_map_contains_key {ev : env.Environment} {q : alloc.sync.Arc Str} {b : Bool}
    (h : storage.Map.contains_key (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref ev.name_map) q = Result.ok b) :
    ∃ o, nameGet ev q = Result.ok o ∧ b = o.isSome := by
  unfold storage.Map.contains_key at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  refine ⟨o, ?_, ?_⟩
  · unfold nameGet
    exact (map_get_stableHash_congr (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
      (core.borrow.BorrowArc Str) PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref ev.name_map) q
      arcStr_stableHash.symm).trans ho
  · cases Result.ok_injective h
    cases o <;> rfl

end Layered.Check
