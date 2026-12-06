import Layered.Check.EnvInsert

/-!
# Interning Names Adds Only Fresh Names

`Environment::name` maps each text it interns to the next index of the name arena. Every name-map
lookup afterwards is the earlier lookup, or a name past the earlier arena.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Layered.Check

/-- The name-map lookup of a live context (`synthetic.rs:96-104`). -/
noncomputable def nameGet (ev : env.Environment) (q : Str) : Result (Option U32) :=
  storage.Map.get (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
    Str.Insts.Leap_kernelStorageStableHash (core.borrow.BorrowArc Str) (alloc.sync.Arc.deref ev.name_map) q

/-- `ev'` has at least `ev`'s names, and each lookup is `ev`'s or a name past `ev`'s arena. -/
def NamesGrow (ev ev' : env.Environment) : Prop :=
  arenaLen ev.names ≤ arenaLen ev'.names ∧
  ∀ q, nameGet ev' q = nameGet ev q ∨ ∃ n : U32, nameGet ev' q = ok (some n) ∧ arenaLen ev.names ≤ n.val

theorem NamesGrow.refl (ev : env.Environment) : NamesGrow ev ev := ⟨le_rfl, fun _ => .inl rfl⟩

theorem NamesGrow.trans {a b c : env.Environment} (h1 : NamesGrow a b) (h2 : NamesGrow b c) :
    NamesGrow a c := by
  refine ⟨h1.1.trans h2.1, fun q => ?_⟩
  rcases h2.2 q with e2 | ⟨n, e2, hn⟩
  · rw [e2]; exact h1.2 q
  · exact .inr ⟨n, e2, h1.1.trans hn⟩

instance : DecidableEq (alloc.sync.Arc Str) := inferInstanceAs (DecidableEq Str)

theorem lawfulEq_str : LawfulEq Str.Insts.CoreCmpEq := by
  intro a b
  rw [Leap.Refinement.Models.eqSpec_str a b]
  congr

theorem lawfulEq_arcStr : LawfulEq (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq) := by
  intro a b
  exact lawfulEq_str a b

private theorem arena_len_val {α : Type} {a : verified_arena.Arena α} {i : Usize}
    (h : verified_arena.Arena.len a = ok i) : i.val = arenaLen a :=
  Leap.Refinement.Terms.arena_len_spec h

private theorem arena_push_len {α : Type} {a a' : verified_arena.Arena α} {x : α}
    (h : verified_arena.Arena.push a x = ok a') : arenaLen a' = arenaLen a + 1 := by
  unfold verified_arena.Arena.push at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have := Leap.Refinement.Models.vec_push_val hv
  simp [arenaLen, this]
  omega

private theorem name_map_mut_spec {ev : env.Environment} {m : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    (h : env.Environment.name_map_mut ev = ok (m, back)) (m' : storage.Map (alloc.sync.Arc Str) U32) :
    m = alloc.sync.Arc.deref ev.name_map ∧ (back m').name_map = m' ∧ (back m').names = ev.names := by
  unfold env.Environment.name_map_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.sync.Arc.make_mut at hmm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
  exact ⟨rfl, rfl, rfl⟩

/-- Writing a fresh name into the name map. -/
private theorem insert_grow {ev ev' : env.Environment} {key : alloc.sync.Arc Str} {n : U32}
    {m2 : storage.Map (alloc.sync.Arc Str) U32}
    (hn : arenaLen ev.names ≤ n.val) (hlen : arenaLen ev.names ≤ arenaLen ev'.names)
    (hins : storage.Map.insert (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
      (alloc.sync.Arc.deref ev.name_map) key n = ok m2)
    (hmap : alloc.sync.Arc.deref ev'.name_map = m2) : NamesGrow ev ev' := by
  refine ⟨hlen, fun q => ?_⟩
  unfold nameGet
  rw [hmap, map_get_insert _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr (f := fun x => x)
    (fun _ => rfl) lawfulEq_str hins q]
  by_cases hq : q = key
  · exact .inr ⟨n, by simp [hq], hn⟩
  · simp only [hq, ↓reduceIte]
    exact .inl trivial

theorem intern_name_grow {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    (h : env.Environment.intern_name ev key = ok (n, ev')) : NamesGrow ev ev' := by
  unfold env.Environment.intern_name at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨n0, hn0, h⟩ := bind_eq_ok h
  have hfresh : n0.val = arenaLen ev.names := by
    rw [← arena_len_val hi]
    obtain ⟨r', hr', hP⟩ := Leap.Refinement.Models.spec_exists
      (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec i)
    rw [hr'] at hr
    cases Result.ok_injective hr
    by_cases hb : i.val ≤ U32.max
    · obtain ⟨x, rfl, hx⟩ := hP.1 hb
      unfold core.result.Result.expect at hn0
      cases Result.ok_injective hn0
      exact hx
    · rw [hP.2 (by omega)] at hn0
      unfold core.result.Result.expect at hn0
      simp at hn0
  obtain ⟨⟨e, back⟩, _, h⟩ := bind_eq_ok h
  cases e with
  | Occupied found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact NamesGrow.refl _
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr p =>
      cases Result.ok_injective h
      cases key1 with
      | Root =>
        obtain ⟨rfl⟩ := Result.ok_injective hs
        exact NamesGrow.refl _
      | Str pre part =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
      | Num pre i1 =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
    | inl t =>
      obtain ⟨key2, pre, part⟩ := t
      change (if pre = 0#u32 then _ else _) = ok (n, ev') at h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
        obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hm1, hmap, hnames⟩ := name_map_mut_spec hnm m2
        subst hm1
        exact insert_grow (by omega) (by rw [hnames, arena_push_len ha2]; omega) hins hmap
      · iterate 18 obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
        obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hm1, hmap, hnames⟩ := name_map_mut_spec hnm m2
        subst hm1
        exact insert_grow (by omega) (by rw [hnames, arena_push_len ha2]; omega) hins hmap

theorem name_loop_grow (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = ok res → NamesGrow ev res.2 := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i res h
  dsimp only at h
  split at h
  · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨⟨ev1, n1, start1⟩, hb, h⟩ := bind_eq_ok h
    obtain ⟨i3, _, h⟩ := bind_eq_ok h
    have hk1 : NamesGrow ev ev1 := by
      cases s1 with
      | inr t =>
        cases Result.ok_injective hb
        split at hs1
        · cases Result.ok_injective hs1
        · obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · cases Result.ok_injective hs1
          · cases Result.ok_injective hs1
            exact NamesGrow.refl _
      | inl _ =>
        obtain ⟨⟨ev2, n2⟩, hb2, hb⟩ := bind_eq_ok hb
        obtain ⟨start2, _, hb⟩ := bind_eq_ok hb
        cases Result.ok_injective hb
        split at hb2
        · obtain ⟨s2, _, hb2⟩ := bind_eq_ok hb2
          obtain ⟨⟨n3, ev3⟩, hsn, hb2⟩ := bind_eq_ok hb2
          cases Result.ok_injective hb2
          unfold env.Environment.str_name at hsn
          obtain ⟨_, _, hsn⟩ := bind_eq_ok hsn
          exact intern_name_grow hsn
        · cases Result.ok_injective hb2
          exact NamesGrow.refl _
    exact hk1.trans (ih ev1 n1 start1 i3 res h)
  · cases Result.ok_injective h
    exact NamesGrow.refl _

theorem name_grow {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = ok (n, ev')) : NamesGrow ev ev' := by
  unfold env.Environment.name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | some n0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact NamesGrow.refl _
  | none =>
    obtain ⟨bytes, _, h⟩ := bind_eq_ok h
    exact name_loop_grow s bytes ev 0#u32 0#usize 0#usize (n, ev') h

/-- `ev'`'s name arena extends `ev`'s in-memory one. -/
def NamesKeep (ev ev' : env.Environment) : Prop :=
  InMemoryArenaWF ev.names → InMemoryArenaWF ev'.names ∧ ArenaExtends ev.names ev'.names

theorem NamesKeep.refl (ev : env.Environment) : NamesKeep ev ev := fun hw => ⟨hw, ArenaExtends.refl _⟩

theorem NamesKeep.trans {a b c : env.Environment} (h1 : NamesKeep a b) (h2 : NamesKeep b c) :
    NamesKeep a c := fun hw =>
  let ⟨hw1, hx1⟩ := h1 hw
  let ⟨hw2, hx2⟩ := h2 hw1
  ⟨hw2, hx1.trans hx2⟩

private theorem names_push_keep {ev ev' : env.Environment} {i : Usize} {x : alloc.sync.Arc Str}
    {a2 : verified_arena.Arena (alloc.sync.Arc Str)}
    (hi : verified_arena.Arena.len ev.names = ok i) (ha2 : verified_arena.Arena.push ev.names x = ok a2)
    (hn : ev'.names = a2) : NamesKeep ev ev' := fun hw => by
  have hb : arenaLen ev.names + 1 ≤ Usize.max + 1 := by
    have h1 := arena_len_val hi
    have h2 : i.val ≤ Usize.max := by scalar_tac
    omega
  obtain ⟨hw', hx, -⟩ := arena_push_spec hw hb ha2
  rw [hn]
  exact ⟨hw', hx⟩

theorem intern_name_keep {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    (h : env.Environment.intern_name ev key = ok (n, ev')) : NamesKeep ev ev' := by
  unfold env.Environment.intern_name at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨e, back⟩, _, h⟩ := bind_eq_ok h
  cases e with
  | Occupied found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact NamesKeep.refl _
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr p =>
      cases Result.ok_injective h
      cases key1 with
      | Root =>
        obtain ⟨rfl⟩ := Result.ok_injective hs
        exact NamesKeep.refl _
      | Str pre part =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
      | Num pre i1 =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
    | inl t =>
      obtain ⟨key2, pre, part⟩ := t
      change (if pre = 0#u32 then _ else _) = ok (n, ev') at h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
        obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact names_push_keep hi ha2 (name_map_mut_spec hnm m2).2.2
      · iterate 18 obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
        obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact names_push_keep hi ha2 (name_map_mut_spec hnm m2).2.2

theorem name_loop_keep (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = ok res → NamesKeep ev res.2 := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i res h
  dsimp only at h
  split at h
  · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨⟨ev1, n1, start1⟩, hb, h⟩ := bind_eq_ok h
    obtain ⟨i3, _, h⟩ := bind_eq_ok h
    have hk1 : NamesKeep ev ev1 := by
      cases s1 with
      | inr t =>
        cases Result.ok_injective hb
        split at hs1
        · cases Result.ok_injective hs1
        · obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · cases Result.ok_injective hs1
          · cases Result.ok_injective hs1
            exact NamesKeep.refl _
      | inl _ =>
        obtain ⟨⟨ev2, n2⟩, hb2, hb⟩ := bind_eq_ok hb
        obtain ⟨start2, _, hb⟩ := bind_eq_ok hb
        cases Result.ok_injective hb
        split at hb2
        · obtain ⟨s2, _, hb2⟩ := bind_eq_ok hb2
          obtain ⟨⟨n3, ev3⟩, hsn, hb2⟩ := bind_eq_ok hb2
          cases Result.ok_injective hb2
          unfold env.Environment.str_name at hsn
          obtain ⟨_, _, hsn⟩ := bind_eq_ok hsn
          exact intern_name_keep hsn
        · cases Result.ok_injective hb2
          exact NamesKeep.refl _
    exact hk1.trans (ih ev1 n1 start1 i3 res h)
  · cases Result.ok_injective h
    exact NamesKeep.refl _

theorem name_keep {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = ok (n, ev')) : NamesKeep ev ev' := by
  unfold env.Environment.name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | some n0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact NamesKeep.refl _
  | none =>
    obtain ⟨bytes, _, h⟩ := bind_eq_ok h
    exact name_loop_keep s bytes ev 0#u32 0#usize 0#usize (n, ev') h

/-- Every name-map answer `ev'` changes from `ev` names a cell of `ev'` holding the queried text. -/
def NewCells (ev ev' : env.Environment) : Prop :=
  InMemoryArenaWF ev.names → ∀ (q : Str) (n : U32), nameGet ev' q = ok (some n) →
    nameGet ev q ≠ ok (some n) → arenaCell ev'.names n.val = some q

theorem NewCells.refl (ev : env.Environment) : NewCells ev ev := fun _ _ _ h h' => absurd h h'

theorem NewCells.trans {a b c : env.Environment} (k1 : NamesKeep a b) (h1 : NewCells a b)
    (h2 : NewCells b c) (k2 : NamesKeep b c) : NewCells a c := fun hw q n hc ha => by
  obtain ⟨hwb, _⟩ := k1 hw
  obtain ⟨_, hxc⟩ := k2 hwb
  by_cases hb : nameGet b q = ok (some n)
  · exact hxc _ _ (h1 hw q n hb ha)
  · exact h2 hwb q n hc hb

private theorem insert_cells {ev ev' : env.Environment} {key : alloc.sync.Arc Str} {n : U32}
    {m2 : storage.Map (alloc.sync.Arc Str) U32}
    (hcell : InMemoryArenaWF ev.names → arenaCell ev'.names n.val = some key)
    (hins : storage.Map.insert (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
      (alloc.sync.Arc.deref ev.name_map) key n = ok m2)
    (hmap : alloc.sync.Arc.deref ev'.name_map = m2) : NewCells ev ev' := fun hw q n' hq hne => by
  unfold nameGet at hq hne
  rw [hmap, map_get_insert _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr (f := fun x => x)
    (fun _ => rfl) lawfulEq_str hins q] at hq
  by_cases e : q = key
  · simp only [e, ↓reduceIte] at hq
    cases Result.ok_injective hq
    rw [e]; exact hcell hw
  · simp only [e, ↓reduceIte] at hq
    exact absurd hq hne

theorem intern_name_cells {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    (h : env.Environment.intern_name ev key = ok (n, ev')) : NewCells ev ev' := by
  unfold env.Environment.intern_name at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨n0, hn0, h⟩ := bind_eq_ok h
  have hfresh : n0.val = arenaLen ev.names := by
    rw [← arena_len_val hi]
    obtain ⟨r', hr', hP⟩ := Leap.Refinement.Models.spec_exists
      (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec i)
    rw [hr'] at hr
    cases Result.ok_injective hr
    by_cases hb : i.val ≤ U32.max
    · obtain ⟨x, rfl, hx⟩ := hP.1 hb
      unfold core.result.Result.expect at hn0
      cases Result.ok_injective hn0
      exact hx
    · rw [hP.2 (by omega)] at hn0
      unfold core.result.Result.expect at hn0
      simp at hn0
  have hb : arenaLen ev.names + 1 ≤ Usize.max + 1 := by
    have h1 := arena_len_val hi
    have h2 : i.val ≤ Usize.max := by scalar_tac
    omega
  obtain ⟨⟨e, back⟩, _, h⟩ := bind_eq_ok h
  cases e with
  | Occupied found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact NewCells.refl _
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr p =>
      cases Result.ok_injective h
      cases key1 with
      | Root =>
        obtain ⟨rfl⟩ := Result.ok_injective hs
        exact NewCells.refl _
      | Str pre part =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
      | Num pre i1 =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
    | inl t =>
      obtain ⟨key2, pre, part⟩ := t
      change (if pre = 0#u32 then _ else _) = ok (n, ev') at h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
        obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
        obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hm1, hmap, hnames⟩ := name_map_mut_spec hnm m2
        subst hm1
        refine insert_cells (fun hw => ?_) hins hmap
        obtain ⟨-, -, -, hc, -⟩ := arena_push_spec hw hb ha2
        rw [hnames, hfresh, hc]
        simp only [lift, alloc.sync.Arc.clone] at ha1
        cases Result.ok_injective ha1
        rfl
      · iterate 14 obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨display, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
        obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
        obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hm1, hmap, hnames⟩ := name_map_mut_spec hnm m2
        subst hm1
        refine insert_cells (fun hw => ?_) hins hmap
        obtain ⟨-, -, -, hc, -⟩ := arena_push_spec hw hb ha2
        rw [hnames, hfresh, hc]
        simp only [lift, alloc.sync.Arc.clone] at ha1
        cases Result.ok_injective ha1
        rfl

theorem name_loop_cells (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = ok res → NewCells ev res.2 ∧ NamesKeep ev res.2 := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i res h
  dsimp only at h
  split at h
  · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨⟨ev1, n1, start1⟩, hb, h⟩ := bind_eq_ok h
    obtain ⟨i3, _, h⟩ := bind_eq_ok h
    have hk1 : NewCells ev ev1 ∧ NamesKeep ev ev1 := by
      cases s1 with
      | inr t =>
        cases Result.ok_injective hb
        split at hs1
        · cases Result.ok_injective hs1
        · obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · cases Result.ok_injective hs1
          · cases Result.ok_injective hs1
            exact ⟨NewCells.refl _, NamesKeep.refl _⟩
      | inl _ =>
        obtain ⟨⟨ev2, n2⟩, hb2, hb⟩ := bind_eq_ok hb
        obtain ⟨start2, _, hb⟩ := bind_eq_ok hb
        cases Result.ok_injective hb
        split at hb2
        · obtain ⟨s2, _, hb2⟩ := bind_eq_ok hb2
          obtain ⟨⟨n3, ev3⟩, hsn, hb2⟩ := bind_eq_ok hb2
          cases Result.ok_injective hb2
          unfold env.Environment.str_name at hsn
          obtain ⟨_, _, hsn⟩ := bind_eq_ok hsn
          exact ⟨intern_name_cells hsn, intern_name_keep hsn⟩
        · cases Result.ok_injective hb2
          exact ⟨NewCells.refl _, NamesKeep.refl _⟩
    obtain ⟨hc2, hk2⟩ := ih ev1 n1 start1 i3 res h
    exact ⟨NewCells.trans hk1.2 hk1.1 hc2 hk2, hk1.2.trans hk2⟩
  · cases Result.ok_injective h
    exact ⟨NewCells.refl _, NamesKeep.refl _⟩

theorem name_cells {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = ok (n, ev')) : NewCells ev ev' := by
  unfold env.Environment.name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | some n0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact NewCells.refl _
  | none =>
    obtain ⟨bytes, _, h⟩ := bind_eq_ok h
    exact (name_loop_cells s bytes ev 0#u32 0#usize 0#usize (n, ev') h).1

end Layered.Check
