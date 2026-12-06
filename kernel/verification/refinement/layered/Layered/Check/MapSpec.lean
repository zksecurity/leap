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
  ∀ a b, E.partialEqInst.eq a b = ok (decide (a = b))

theorem search_find {B : core.borrow.Borrow K Q} {f : K → Q} (hB : ∀ x, B.borrow x = ok (f x))
    {E : core.cmp.Eq Q} (hE : LawfulEq E) (q : Q) :
    ∀ l : List (K × V), FiniteMap.search B E q l = ok (l.find? (fun p => decide (f p.1 = q)))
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
    (hB : ∀ x, B.borrow x = ok (f x)) (H1 : core.hash.Hash Q) {E1 : core.cmp.Eq Q} (hE : LawfulEq E1)
    (m : std.collections.hash.map.HashMap K V S A) (q : Q) :
    std.collections.hash.map.HashMap.get E H build B H1 E1 m q =
      ok ((m.contents.entries.find? (fun p => decide (f p.1 = q))).map Prod.snd) := by
  simp only [std.collections.hash.map.HashMap.get, search_find hB hE, bind_ok]

theorem hashset_contains (E : core.cmp.Eq K) (H : core.hash.Hash K) {B : core.borrow.Borrow K Q}
    {f : K → Q} (hB : ∀ x, B.borrow x = ok (f x)) (H1 : core.hash.Hash Q) {E1 : core.cmp.Eq Q}
    (hE : LawfulEq E1) (st : std.collections.hash.set.HashSet K S A) (q : Q) :
    std.collections.hash.set.HashSet.contains E H build B H1 E1 st q =
      ok ((st.map.contents.entries.find? (fun p => decide (f p.1 = q))).isSome) := by
  simp only [std.collections.hash.set.HashSet.contains, search_find hB hE, bind_ok]

theorem hashmap_insert [DecidableEq K] (E : core.cmp.Eq K) (H : core.hash.Hash K) (hE : LawfulEq E)
    {m m' : std.collections.hash.map.HashMap K V S A} {k : K} {v : V}
    {old : Option V} (h : std.collections.hash.map.HashMap.insert E H build m k v = ok (old, m')) :
    m'.contents = m.contents.put k v := by
  unfold std.collections.hash.map.HashMap.insert at h
  rw [search_find (B := ⟨fun k => ok k⟩) (f := id) (fun _ => rfl) hE] at h
  simp only [bind_ok] at h
  generalize hf : List.find? (fun p => decide (id p.1 = k)) m.contents.entries = fo at h
  have hkey : ∀ p, fo = some p → p.1 = k := fun p hp => by
    subst hf; simpa using List.find?_some hp
  obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
  cases (Prod.mk.inj (Result.ok_injective h)).2
  have hput : ∀ key, KernelModel.withContents m (m.contents.put key v) = ok m' →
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
    (h : std.collections.hash.set.HashSet.remove E H build (core.borrow.Borrow.Blanket K) H E st k = ok (b, st'))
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
    (B : core.borrow.Borrow K Q) (key : Q) (val : alloc.sync.Arc (storage.FlatMap K V))
    (slots : Slice U64) (hash : U32) :
    ∀ (n : Nat) (s remaining : Usize), remaining.val = n → ∀ m1 m2 : storage.Map K V,
      storage.Map.get_base_loop H E B m1 key val slots hash s remaining =
      storage.Map.get_base_loop H E B m2 key val slots hash s remaining := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s remaining hn m1 m2
    rw [storage.Map.get_base_loop]
    conv_rhs => rw [storage.Map.get_base_loop]
    by_cases hpos : remaining > 0#usize
    · have hpos' : 0 < remaining.val := by simpa using hpos
      obtain ⟨r1, hr1, hr1v⟩ := Leap.Refinement.Models.usize_sub_one_ok remaining hpos'
      have IH : ∀ s', storage.Map.get_base_loop H E B m1 key val slots hash s' r1 =
          storage.Map.get_base_loop H E B m2 key val slots hash s' r1 :=
        fun s' => ih r1.val (by omega) s' r1 rfl m1 m2
      simp only [hpos, ↓reduceIte, hr1, bind_ok]
      congr 1; funext entry
      by_cases he : entry = 0#u64
      · simp [he]
      · simp only [he, ↓reduceIte, Aeneas.Std.bind_assoc]
        congr 1; funext i
        congr 1; funext i1
        congr 1; funext s2
        cases s2 with
        | inl _ =>
          simp only [Aeneas.Std.bind_assoc, lift, bind_ok]
          congr 1; funext x
          congr 1; funext x1
          exact IH _
        | inr o => simp
    · simp only [hpos, ↓reduceIte]

/-- A flat map lookup reads only the map's flat table. -/
theorem get_base_flat {K V Q : Type} (H : core.hash.Hash K) (E : core.cmp.Eq K) (S : storage.StableHash K)
    (H1 : core.hash.Hash Q) (E1 : core.cmp.Eq Q) (S1 : storage.StableHash Q) (B : core.borrow.Borrow K Q)
    {m m' : storage.Map K V} (hf : m'.flat = m.flat) (q : Q) :
    storage.Map.get_base H E S H1 E1 S1 B m' q = storage.Map.get_base H E S H1 E1 S1 B m q := by
  unfold storage.Map.get_base
  rw [hf]
  congr 1; funext o
  cases o with
  | none => rfl
  | some val =>
    dsimp only
    congr 1; funext fm
    congr 1; funext s
    cases s with
    | inl slots =>
      dsimp only
      congr 1; funext hash
      congr 1; funext s1
      rw [get_base_loop_irrel H E1 B q val slots hash _ s1 (Slice.len slots) rfl m' m]
    | inr o1 => rfl

section
variable (H : core.hash.Hash K) (E : core.cmp.Eq K) (S : storage.StableHash K) (H1 : core.hash.Hash Q)
  (E1 : core.cmp.Eq Q) (S1 : storage.StableHash Q) {B : core.borrow.Borrow K Q} {f : K → Q}

theorem map_get_congr (hB : ∀ x, B.borrow x = ok (f x)) (hE1 : LawfulEq E1)
    {m m' : storage.Map K V} (q : Q)
    (hl : m'.«local».contents.entries.find? (fun p => decide (f p.1 = q)) =
      m.«local».contents.entries.find? (fun p => decide (f p.1 = q)))
    (hr : m'.removed.map.contents.entries.find? (fun p => decide (f p.1 = q)) =
      m.removed.map.contents.entries.find? (fun p => decide (f p.1 = q)))
    (hf : m'.flat = m.flat) :
    storage.Map.get H E S H1 E1 S1 B m' q = storage.Map.get H E S H1 E1 S1 B m q := by
  unfold storage.Map.get
  rw [hashmap_get _ E H hB H1 hE1, hashmap_get _ E H hB H1 hE1, hl, bind_ok, bind_ok, hf,
    hashset_contains _ E H hB H1 hE1, hashset_contains _ E H hB H1 hE1, hr, get_base_flat H E S H1 E1 S1 _ hf q]

private theorem map_get_local (hB : ∀ x, B.borrow x = ok (f x)) (hE1 : LawfulEq E1)
    {m : storage.Map K V} {k : K} {v : V}
    (hl : m.«local».contents.entries.find? (fun p => decide (f p.1 = f k)) = some (k, v)) :
    storage.Map.get H E S H1 E1 S1 B m (f k) = ok (some v) := by
  unfold storage.Map.get
  rw [hashmap_get _ E H hB H1 hE1, hl, bind_ok]
  rfl

/-- A lookup after `Map::insert` returns the inserted value at its key and the earlier lookup
elsewhere. -/
theorem map_get_insert [DecidableEq K] (C : core.clone.Clone K) (hE : LawfulEq E) (hB : ∀ x, B.borrow x = ok (f x))
    (hE1 : LawfulEq E1) {m m' : storage.Map K V} {k : K} {v : V}
    (h : storage.Map.insert H E S C m k v = ok m') (q : Q) :
    storage.Map.get H E S H1 E1 S1 B m' q =
      if q = f k then ok (some v) else storage.Map.get H E S H1 E1 S1 B m q := by
  have finish : ∀ m'' : storage.Map K V, m''.«local».contents = m.«local».contents.put k v →
      (∀ q, q ≠ f k → m''.removed.map.contents.entries.find? (fun p => decide (f p.1 = q)) =
        m.removed.map.contents.entries.find? (fun p => decide (f p.1 = q))) →
      m''.flat = m.flat →
      storage.Map.get H E S H1 E1 S1 B m'' q =
        if q = f k then ok (some v) else storage.Map.get H E S H1 E1 S1 B m q := by
    intro m'' hl hr hf
    by_cases hq : q = f k
    · subst hq
      simp only [↓reduceIte]
      exact map_get_local H E S H1 E1 S1 hB hE1 (by rw [hl, find_put]; simp)
    · simp only [hq, ↓reduceIte]
      exact map_get_congr H E S H1 E1 S1 hB hE1 q (by rw [hl, find_put]; simp [hq]) (hr q hq) hf
  unfold storage.Map.insert at h
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  have branchB : sm = Sum.inl () → storage.Map.get H E S H1 E1 S1 B m' q =
      if q = f k then ok (some v) else storage.Map.get H E S H1 E1 S1 B m q := by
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
    (hC : ∀ x, C.clone x = ok x) (hE : LawfulEq E) (hB : ∀ x, B.borrow x = ok (f x)) (hE1 : LawfulEq E1)
    {m : storage.Map K V} {k kk : K} {v : V} {ve ve1 ve2 : storage.VacantEntry K V}
    {back : storage.Entry K V → storage.Map K V} {wkb : storage.VacantEntry K V → storage.VacantEntry K V}
    (he : storage.Map.entry H E S C CV m k = ok (.Vacant ve, back))
    (hwk : storage.VacantEntry.with_key H E S C ve = ok ((kk, ve1), wkb))
    (hins : storage.VacantEntry.insert H E S C ve1 v = ok ve2) :
    kk = k ∧ ∀ q, storage.Map.get H E S H1 E1 S1 B (back (.Vacant (wkb ve2))) q =
      if q = f k then ok (some v) else storage.Map.get H E S H1 E1 S1 B m q := by
  have hover : storage.Map.overlay_entry H E S C CV m k = ok (.Vacant ve, back) →
      kk = k ∧ ∀ q, storage.Map.get H E S H1 E1 S1 B (back (.Vacant (wkb ve2))) q =
        if q = f k then ok (some v) else storage.Map.get H E S H1 E1 S1 B m q := by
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
      exact ⟨rfl, fun q => map_get_insert H E S H1 E1 S1 C hE hB hE1 hmi q⟩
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
        rw [search_find (B := ⟨fun k => ok k⟩) (f := id) (fun _ => rfl) hE] at hf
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
              exact map_get_local H E S H1 E1 S1 hB hE1 (by simp only [find_put]; simp)
            · simp only [hq, ↓reduceIte]
              exact map_get_congr H E S H1 E1 S1 hB hE1 q (by simp only [find_put]; simp [hq]) rfl rfl
          · simp only [hsz, ↓reduceDIte] at hent
            simp at hent
    · exact hover he
  · exact hover he

/-- `Map::entry` at a key it holds: committing the entry back leaves every lookup as it was. -/
theorem map_get_entry_occupied [DecidableEq K] (C : core.clone.Clone K) (CV : core.clone.Clone V)
    (hE : LawfulEq E) (hB : ∀ x, B.borrow x = ok (f x)) (hE1 : LawfulEq E1)
    {m : storage.Map K V} {k : K} {t : V} {back : storage.Entry K V → storage.Map K V}
    (he : storage.Map.entry H E S C CV m k = ok (.Occupied t, back)) (e : storage.Entry K V) (q : Q) :
    storage.Map.get H E S H1 E1 S1 B (back e) q = storage.Map.get H E S H1 E1 S1 B m q := by
  have hover : storage.Map.overlay_entry H E S C CV m k = ok (.Occupied t, back) →
      storage.Map.get H E S H1 E1 S1 B (back e) q = storage.Map.get H E S H1 E1 S1 B m q := by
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
        rw [search_find (B := ⟨fun k => ok k⟩) (f := id) (fun _ => rfl) hE] at hf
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
          exact map_get_congr H E S H1 E1 S1 hB hE1 q (by simp only; rw [hsame]) rfl rfl
    · exact hover he
  · exact hover he

/-- `Map::entry` reports a vacant entry only at a key the map does not hold. -/
theorem map_get_entry_vacant_none [DecidableEq K] (C : core.clone.Clone K) (CV : core.clone.Clone V) (hE : LawfulEq E)
    {m : storage.Map K V} {k : K} {ve : storage.VacantEntry K V} {back : storage.Entry K V → storage.Map K V}
    (he : storage.Map.entry H E S C CV m k = ok (.Vacant ve, back)) :
    storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) m k = ok none := by
  have hover : storage.Map.overlay_entry H E S C CV m k = ok (.Vacant ve, back) →
      storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) m k = ok none := by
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
        rw [search_find (B := ⟨fun k => ok k⟩) (f := id) (fun _ => rfl) hE] at hf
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

/-- `VacantEntry::with_key` on the entry `Map::entry` returns at a key reports that key. -/
theorem map_entry_with_key (C : core.clone.Clone K) (CV : core.clone.Clone V)
    (hC : ∀ x, C.clone x = ok x)
    {m : storage.Map K V} {k kk : K} {ve ve1 : storage.VacantEntry K V}
    {back : storage.Entry K V → storage.Map K V} {wkb : storage.VacantEntry K V → storage.VacantEntry K V}
    (he : storage.Map.entry H E S C CV m k = ok (.Vacant ve, back))
    (hwk : storage.VacantEntry.with_key H E S C ve = ok ((kk, ve1), wkb)) : kk = k := by
  have hover : storage.Map.overlay_entry H E S C CV m k = ok (.Vacant ve, back) → kk = k := by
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
  dsimp only at he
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

/-- `Map::entry` reports an occupied entry with the value the map holds at the key. -/
theorem map_get_entry_occupied_val [DecidableEq K] (C : core.clone.Clone K) (CV : core.clone.Clone V)
    (hCV : ∀ x, CV.clone x = ok x) (hE : LawfulEq E)
    {m : storage.Map K V} {k : K} {t : V} {back : storage.Entry K V → storage.Map K V}
    (he : storage.Map.entry H E S C CV m k = ok (.Occupied t, back)) :
    storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) m k = ok (some t) := by
  have hover : storage.Map.overlay_entry H E S C CV m k = ok (.Occupied t, back) →
      storage.Map.get H E S H E S (core.borrow.Borrow.Blanket K) m k = ok (some t) := by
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
        rw [search_find (B := ⟨fun k => ok k⟩) (f := id) (fun _ => rfl) hE] at hf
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

#print axioms map_get_insert
#print axioms map_get_entry_occupied_val
#print axioms map_entry_with_key
#print axioms map_get_entry_vacant_none
#print axioms map_get_entry_occupied
#print axioms map_get_entry_vacant

/-- Membership in a hash set. -/
def SetMem {K S A : Type} (st : std.collections.hash.set.HashSet K S A) (k : K) : Prop :=
  k ∈ st.map.contents.entries.map Prod.fst

theorem withContents_ok {K V S A : Type} {m m' : std.collections.hash.map.HashMap K V S A}
    {c : KernelModel.FiniteMap K V} (h : KernelModel.withContents m c = ok m') : m'.contents = c := by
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
    (h : std.collections.hash.set.HashSet.insert E H build seen k = ok (b, seen')) :
    (b = true → ¬ SetMem seen k) ∧ (b = false → SetMem seen k) ∧
      ∀ q, SetMem seen' q ↔ q = k ∨ SetMem seen q := by
  unfold std.collections.hash.set.HashSet.insert std.collections.hash.map.HashMap.insert at h
  rw [search_find (B := ⟨fun k => ok k⟩) (f := id) (fun _ => rfl) hE] at h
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

end Layered.Check
