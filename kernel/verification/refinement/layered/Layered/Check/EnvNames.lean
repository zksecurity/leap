import Layered.Check.EnvInsert

/-!
# Interning Names Adds Only Fresh Names

`Environment::name` maps each text it interns to the next index of the name arena. Every name-map
lookup in the resulting bounded arena is the earlier lookup, or a name past the earlier arena.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Layered.Check

/-- `ev'` has at least `ev`'s names, and while its length fits in `usize`, each lookup is the old answer or a fresh name. -/
def NamesGrow (ev ev' : env.Environment) : Prop :=
  arenaLen ev.names ≤ arenaLen ev'.names ∧
  (arenaLen ev'.names ≤ Usize.max → ∀ q, nameGet ev' q = nameGet ev q ∨
    ∃ n : U32, nameGet ev' q = Result.ok (some n) ∧ arenaLen ev.names ≤ n.val)

theorem NamesGrow.refl (ev : env.Environment) : NamesGrow ev ev := ⟨le_rfl, fun _ _ => .inl rfl⟩

theorem NamesGrow.trans {a b c : env.Environment} (h1 : NamesGrow a b) (h2 : NamesGrow b c) :
    NamesGrow a c := by
  refine ⟨h1.1.trans h2.1, fun hb q => ?_⟩
  rcases h2.2 hb q with e2 | ⟨n, e2, hn⟩
  · rw [e2]; exact h1.2 (h2.1.trans hb) q
  · exact .inr ⟨n, e2, h1.1.trans hn⟩

instance : DecidableEq (alloc.sync.Arc Str) := inferInstanceAs (DecidableEq Str)

theorem lawfulEq_str : LawfulEq Str.Insts.CoreCmpEq := by
  intro a b
  rw [Leap.Refinement.Models.eqSpec_str a b]
  congr

theorem lawfulEq_arcStr : LawfulEq (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq) := by
  intro a b
  exact lawfulEq_str a b

private theorem arena_push_len {α : Type} {a a' : verified_arena.Arena α} {x : α}
    (h : verified_arena.Arena.push a x = Result.ok a') : arenaLen a' = arenaLen a + 1 := by
  unfold verified_arena.Arena.push at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have := Leap.Refinement.Models.vec_push_val hv
  simp [arenaLen, this]
  omega

private theorem name_map_mut_spec {ev : env.Environment} {m : storage.Map (alloc.sync.Arc Str) U32}
    {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
    (h : env.Environment.name_map_mut ev = Result.ok (m, back)) (m' : storage.Map (alloc.sync.Arc Str) U32) :
    m = alloc.sync.Arc.deref ev.name_map ∧ (back m').name_map = m' ∧ (back m').names = ev.names := by
  unfold env.Environment.name_map_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold alloc.sync.Arc.make_mut at hmm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
  exact ⟨rfl, rfl, rfl⟩

/-- A name handle returned by the checked narrowing conversion has the input index's value. -/
theorem name_index_val {i : Usize} {r : core.result.Result U32 core.num.error.TryFromIntError}
    {n : U32} {msg : Str}
    (hr : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i = Result.ok r)
    (hn0 : core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug r msg = Result.ok n) :
    n.val = i.val := by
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

/-- The guarded name handle leaves space for one more arena cell on either pointer width. -/
theorem name_index_room {n : U32}
    (hne : (UScalar.cast .Usize n != core.num.Usize.MAX) = true) : n.val < Usize.max := by
  have ne : UScalar.cast .Usize n ≠ core.num.Usize.MAX := by simpa using hne
  have hb : (UScalar.cast .Usize n).val ≤ Usize.max := by scalar_tac
  rw [U32.cast_Usize_val_eq] at hb
  apply Nat.lt_of_le_of_ne hb
  intro eq
  apply ne
  exact UScalar.eq_of_val_eq (by simpa [U32.cast_Usize_val_eq, core.num.Usize.MAX] using eq)

/-- Interning keeps existing live bindings and extends the parallel name-key arena. -/
structure NameInternFrame (ev ev' : env.Environment) : Prop where
  grow : NamesGrow ev ev'
  bindings : ∀ q m, nameGet ev q = Result.ok (some m) → nameGet ev' q = Result.ok (some m)
  keys : ArenaWF ev.names → ArenaWF ev.name_keys → arenaLen ev.name_keys = arenaLen ev.names →
    ArenaWF ev'.names ∧ ArenaWF ev'.name_keys ∧ arenaLen ev'.name_keys = arenaLen ev'.names ∧
    ArenaExtends ev.name_keys ev'.name_keys

private theorem NameInternFrame.refl (ev : env.Environment) : NameInternFrame ev ev :=
  ⟨.refl _, fun _ _ h => h, fun hn hk he => ⟨hn, hk, he, .refl _⟩⟩

theorem NameInternFrame.trans {a b c : env.Environment} (ab : NameInternFrame a b) (bc : NameInternFrame b c) :
    NameInternFrame a c := by
  refine ⟨ab.grow.trans bc.grow, fun q m h => bc.bindings q m (ab.bindings q m h), ?_⟩
  intro hn hk he
  obtain ⟨hn1, hk1, he1, hx1⟩ := ab.keys hn hk he
  obtain ⟨hn2, hk2, he2, hx2⟩ := bc.keys hn1 hk1 he1
  exact ⟨hn2, hk2, he2, hx1.trans hx2⟩

/-- `record_new_name` pushes the key and the display, and changes the name map only by binding the
display, unbound before, to `n`. -/
theorem record_new_name_spec {ev ev' : env.Environment} {n n' : U32} {key : env.NameKey}
    {display : alloc.sync.Arc Str} {track : Bool}
    (h : env.Environment.record_new_name ev n key display track = Result.ok (n', ev')) :
    n' = n ∧ verified_arena.Arena.push ev.name_keys key = Result.ok ev'.name_keys ∧
      verified_arena.Arena.push ev.names display = Result.ok ev'.names ∧
      (∀ q, nameGet ev' q = nameGet ev q ∨
        (q = display ∧ nameGet ev q = Result.ok none ∧ nameGet ev' q = Result.ok (some n))) ∧
      (track = true → ∃ m, nameGet ev' display = Result.ok (some m)) := by
  unfold env.Environment.record_new_name at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    cases Result.ok_injective h
    cases track with
    | true => simp at hs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨s1, -, hs⟩ := bind_eq_ok hs
      obtain ⟨b, -, hs⟩ := bind_eq_ok hs
      split at hs
      · simp at hs
      · obtain ⟨a1, ha1, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        exact ⟨rfl, ha, ha1, fun q => .inl rfl, fun ht => by cases ht⟩
  | inl u =>
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.clone] at ha1
    cases Result.ok_injective ha1
    obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨mm, hm, h⟩ := bind_eq_ok h
      simp only [lift] at hm
      cases Result.ok_injective hm
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      split at h
      · rename_i hb1t
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨rfl, ha, ha2, fun q => .inl rfl, fun _ => ?_⟩
        obtain ⟨o, ho, hbo⟩ := name_map_contains_key hb1
        cases o with
        | none => simp [hb1t] at hbo
        | some m => exact ⟨m, ho⟩
      · rename_i hb1f
        obtain ⟨⟨m1, back⟩, hmm, h⟩ := bind_eq_ok h
        obtain ⟨m2, hm2, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        unfold env.Environment.name_map_mut at hmm
        obtain ⟨⟨i, i1⟩, -, hmm⟩ := bind_eq_ok hmm
        obtain ⟨⟨mm', mb⟩, hmk, hmm⟩ := bind_eq_ok hmm
        simp only [alloc.sync.Arc.make_mut] at hmk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmk)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
        obtain ⟨o, ho, hbo⟩ := name_map_contains_key hb1
        have hnone : nameGet ev display = Result.ok none := by
          cases o with
          | none => exact ho
          | some _ => exact absurd (by simpa using hbo) hb1f
        refine ⟨rfl, ha, ha2, fun q => ?_, fun _ => ⟨n, ?_⟩⟩
        by_cases hq : q = display
        · subst hq
          refine .inr ⟨rfl, hnone, ?_⟩
          unfold nameGet
          simp only [alloc.sync.Arc.deref]
          rw [map_get_insert _ _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr (f := id) (fun _ => rfl)
            lawfulEq_str hm2 q]
          simp
        · refine .inl ?_
          unfold nameGet
          simp only [alloc.sync.Arc.deref]
          rw [map_get_insert _ _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr (f := id) (fun _ => rfl)
            lawfulEq_str hm2 q, ite_eq_right (show ¬ q = id display from hq)]
        · unfold nameGet
          simp only [alloc.sync.Arc.deref]
          rw [map_get_insert _ _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr (f := id) (fun _ => rfl)
            lawfulEq_str hm2 display]
          simp
    · obtain ⟨⟨o, gb⟩, hgm, h⟩ := bind_eq_ok h
      rw [alloc.sync.Arc.get_mut.eq_source] at hgm
      simp only [alloc.sync.Arc.get_mut.source] at hgm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hgm)
      simp only at h
      obtain ⟨⟨b1, map1⟩, hia, h⟩ := bind_eq_ok h
      have hspec := map_get_insert_if_absent _ _ _ Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
        Str.Insts.Leap_kernelStorageStableHash _ (core.clone.CloneArc Str) lawfulEq_arcStr
        (B := core.borrow.BorrowArc Str) (f := id) (fun _ => rfl) lawfulEq_str hia
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      split at h
      · rename_i hb1t
        obtain ⟨⟨i, i1⟩, -, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨habs, heq⟩ := hspec.1 hb1t
        have hc : storage.Map.contains_key (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
            (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
            alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
            (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
            (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
            alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
            (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
            PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref ev.name_map) display =
              Result.ok false := by
          unfold storage.Map.contains_key
          simp only [alloc.sync.Arc.deref] at habs ⊢
          rw [habs, bind_ok]
          rfl
        obtain ⟨o, ho, hbo⟩ := name_map_contains_key hc
        have hnone : nameGet ev display = Result.ok none := by
          cases o with
          | none => exact ho
          | some _ => simp at hbo
        refine ⟨rfl, ha, ha2, fun q => ?_, fun _ => ⟨n, ?_⟩⟩
        by_cases hq : q = display
        · subst hq
          refine .inr ⟨rfl, hnone, ?_⟩
          unfold nameGet
          simp only [alloc.sync.Arc.deref, Option.getD]
          rw [heq q]
          simp
        · refine .inl ?_
          unfold nameGet
          simp only [alloc.sync.Arc.deref, Option.getD]
          rw [heq q, ite_eq_right (show ¬ q = id display from hq)]
        · unfold nameGet
          simp only [alloc.sync.Arc.deref, Option.getD]
          rw [heq display]
          simp
      · rename_i hb1f
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hmeq, w, hw⟩ := hspec.2 (by simpa using hb1f)
        refine ⟨rfl, ha, ha2, fun q => .inl ?_, fun _ => ?_⟩
        · unfold nameGet
          simp only [Option.getD, hmeq]
        · have hc : storage.Map.contains_key (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
              (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
              alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
              (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
              (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
              alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
              (core.borrow.Borrow.Blanket (alloc.sync.Arc Str))
              PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref ev.name_map) display = Result.ok true := by
            unfold storage.Map.contains_key
            simp only [alloc.sync.Arc.deref] at hw ⊢
            rw [hw, bind_ok]
            rfl
          obtain ⟨o, ho, hbo⟩ := name_map_contains_key hc
          cases o with
          | none => simp at hbo
          | some m =>
            refine ⟨m, ?_⟩
            unfold nameGet at ho ⊢
            simp only [Option.getD, hmeq]
            exact ho

/-- `intern_name_in` either rewrites only the interning map, or records the key's display at the next
name, which the bounded name arena has room for. -/
private theorem intern_name_in_cases {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    (∃ m, ev' = { ev with name_intern := m }) ∨
      ∃ (i : Usize) (display : alloc.sync.Arc Str) (key' : env.NameKey),
        verified_arena.Arena.len ev.names = Result.ok i ∧ n.val = i.val ∧ n.val < Usize.max ∧
        verified_arena.Arena.push ev.name_keys key' = Result.ok ev'.name_keys ∧
        verified_arena.Arena.push ev.names display = Result.ok ev'.names ∧
        ∀ q, nameGet ev' q = nameGet ev q ∨
          (q = display ∧ nameGet ev q = Result.ok none ∧ nameGet ev' q = Result.ok (some n)) := by
  unfold env.Environment.intern_name_in at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨n0, hn0, h⟩ := bind_eq_ok h
  have hidx := name_index_val hr hn0
  obtain ⟨⟨e, back⟩, he, h⟩ := bind_eq_ok h
  cases e with
  | Occupied found =>
    cases Result.ok_injective h
    exact .inl ⟨_, rfl⟩
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, hwk, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr p =>
      cases Result.ok_injective h
      cases key1 with
      | Root =>
        cases Result.ok_injective hs
        exact .inl ⟨_, rfl⟩
      | Str pre part =>
        obtain ⟨⟨_, _⟩, -, hs⟩ := bind_eq_ok hs
        simp only [Aeneas.Std.uncurry_apply_pair] at hs
        cases Result.ok_injective hs
      | Num pre i1 =>
        obtain ⟨⟨_, _⟩, -, hs⟩ := bind_eq_ok hs
        simp only [Aeneas.Std.uncurry_apply_pair] at hs
        cases Result.ok_injective hs
    | inl t =>
      obtain ⟨buf1, key2, display⟩ := t
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      simp only [lift] at hi1
      cases Result.ok_injective hi1
      obtain ⟨⟨⟩, hguard, h⟩ := bind_eq_ok h
      obtain ⟨entry2, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨found, self1⟩, hrec, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨rfl, hkeys, hnames, hget, -⟩ := record_new_name_spec hrec
      exact .inr ⟨i, display, key2, hi, hidx, name_index_room (Layered.Terms.massert_ok hguard), hkeys, hnames, hget⟩

theorem intern_name_frame {ev ev' : env.Environment} {key : env.NameKey} {n : U32} {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) : NameInternFrame ev ev' := by
  rcases intern_name_in_cases h with ⟨m, rfl⟩ | ⟨i, display, key', hi, hidx, hroomN, hkeys, hnames, hget⟩
  · exact ⟨⟨le_rfl, fun _ _ => .inl rfl⟩, fun _ _ h => h, fun hn hk he => ⟨hn, hk, he, .refl _⟩⟩
  · have hlen := arena_push_len hnames
    refine ⟨⟨by omega, fun hb q => ?_⟩, fun q m hold => ?_, fun hn hk hl => ?_⟩
    · rcases hget q with e | ⟨-, -, e⟩
      · exact .inl e
      · exact .inr ⟨n, e, (hidx.trans (arena_len_of_bounded (by omega) hi)).symm.le⟩
    · rcases hget q with e | ⟨-, e0, -⟩
      · rw [e]; exact hold
      · rw [e0] at hold
        cases Result.ok_injective hold
    · have hroom : arenaLen ev.names < Usize.max := by
        rw [← arena_len_of_bounded hn.bounded hi, ← hidx]; exact hroomN
      obtain ⟨hn', -, hln, -⟩ := arena_push_wf hn hroom hnames
      obtain ⟨hk', hxk, hlk, -⟩ := arena_push_wf hk (hl ▸ hroom) hkeys
      exact ⟨hn', hk', by rw [hlk, hln, hl], hxk⟩

theorem intern_name_grow {ev ev' : env.Environment} {key : env.NameKey} {n : U32} {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) : NamesGrow ev ev' :=
  (intern_name_frame h).grow

/-- `ev'`'s name arena extends `ev`'s in-memory one. -/
def NamesKeep (ev ev' : env.Environment) : Prop :=
  ArenaWF ev.names → ArenaWF ev'.names ∧ ArenaExtends ev.names ev'.names

theorem NamesKeep.refl (ev : env.Environment) : NamesKeep ev ev := fun hw => ⟨hw, ArenaExtends.refl _⟩

theorem NamesKeep.trans {a b c : env.Environment} (h1 : NamesKeep a b) (h2 : NamesKeep b c) :
    NamesKeep a c := fun hw =>
  let ⟨hw1, hx1⟩ := h1 hw
  let ⟨hw2, hx2⟩ := h2 hw1
  ⟨hw2, hx1.trans hx2⟩

private theorem names_push_keep {ev ev' : env.Environment} {i : Usize} {x : alloc.sync.Arc Str}
    {a2 : verified_arena.Arena (alloc.sync.Arc Str)}
    (hi : verified_arena.Arena.len ev.names = Result.ok i) (hroom : i.val < Usize.max)
    (ha2 : verified_arena.Arena.push ev.names x = Result.ok a2)
    (hn : ev'.names = a2) : NamesKeep ev ev' := fun hw => by
  have hb : arenaLen ev.names < Usize.max := (arena_len_of_bounded hw.bounded hi) ▸ hroom
  obtain ⟨hw', hx, -⟩ := arena_push_wf hw hb ha2
  rw [hn]
  exact ⟨hw', hx⟩

theorem intern_name_keep {ev ev' : env.Environment} {key : env.NameKey} {n : U32} {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) : NamesKeep ev ev' := by
  rcases intern_name_in_cases h with ⟨m, rfl⟩ | ⟨i, display, key', hi, hidx, hroomN, -, hnames, -⟩
  · exact fun hw => ⟨hw, ArenaExtends.refl _⟩
  · exact names_push_keep hi (hidx ▸ hroomN) hnames rfl

/-- Every name-map answer `ev'` changes from `ev` names a cell of `ev'` holding the queried text. -/
def NewCells (ev ev' : env.Environment) : Prop :=
  ArenaWF ev.names → ∀ (q : Str) (n : U32), nameGet ev' q = Result.ok (some n) →
    nameGet ev q ≠ Result.ok (some n) → arenaCell ev'.names n.val = some q

theorem NewCells.refl (ev : env.Environment) : NewCells ev ev := fun _ _ _ h h' => absurd h h'

theorem NewCells.trans {a b c : env.Environment} (k1 : NamesKeep a b) (h1 : NewCells a b)
    (h2 : NewCells b c) (k2 : NamesKeep b c) : NewCells a c := fun hw q n hc ha => by
  obtain ⟨hwb, _⟩ := k1 hw
  obtain ⟨_, hxc⟩ := k2 hwb
  by_cases hb : nameGet b q = Result.ok (some n)
  · exact hxc _ _ (h1 hw q n hb ha)
  · exact h2 hwb q n hc hb

theorem intern_name_cells {ev ev' : env.Environment} {key : env.NameKey} {n : U32} {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) : NewCells ev ev' := by
  rcases intern_name_in_cases h with ⟨m, rfl⟩ | ⟨i, display, key', hi, hidx, hroomN, -, hnames, hget⟩
  · exact fun _ _ _ hq hne => absurd hq hne
  · intro hw q m hq hne
    rcases hget q with e | ⟨rfl, -, e⟩
    · exact absurd (e.symm.trans hq) hne
    · rw [e] at hq
      cases Result.ok_injective hq
      have hroom : arenaLen ev.names < Usize.max := by
        rw [← arena_len_of_bounded hw.bounded hi, ← hidx]; exact hroomN
      obtain ⟨-, -, -, hcell, -⟩ := arena_push_wf hw hroom hnames
      rw [hidx, arena_len_of_bounded hw.bounded hi]
      exact hcell

/-- Interning frames carry over between environments with the same names, name keys and name map. -/
private theorem interning_of_tables {a b c : env.Environment}
    (h : NameInternFrame b c ∧ NamesKeep b c ∧ NewCells b c)
    (hN : b.names = a.names) (hK : b.name_keys = a.name_keys) (hM : b.name_map = a.name_map) :
    NameInternFrame a c ∧ NamesKeep a c ∧ NewCells a c := by
  obtain ⟨f, k, c'⟩ := h
  have hg : ∀ q, nameGet b q = nameGet a q := fun q => by unfold nameGet; rw [hM]
  refine ⟨⟨⟨by rw [← hN]; exact f.grow.1, fun hb q => ?_⟩, fun q m hq => f.bindings q m ((hg q).trans hq),
    fun hn hk he => ?_⟩, fun hw => ?_, fun hw q m hq hne => ?_⟩
  · rcases f.grow.2 hb q with e | ⟨m, e, hm⟩
    · exact .inl (e.trans (hg q))
    · exact .inr ⟨m, e, by rw [← hN]; exact hm⟩
  · rw [← hN] at hn he
    rw [← hK] at hk he
    obtain ⟨h1, h2, h3, h4⟩ := f.keys hn hk he
    rw [← hK]
    exact ⟨h1, h2, h3, h4⟩
  · rw [← hN] at hw ⊢
    exact k hw
  · rw [← hN] at hw
    exact c' hw q m hq (by rw [hg q]; exact hne)

/-- `record_new_name` at the next name, for which the bounded name arena has room, grows the name tables. -/
private theorem record_new_name_all {E E' : env.Environment} {n n' : U32} {key : env.NameKey}
    {display : alloc.sync.Arc Str} {track : Bool}
    (h : env.Environment.record_new_name E n key display track = Result.ok (n', E'))
    (hidx : arenaLen E.names ≤ Usize.max → n.val = arenaLen E.names) (hroom : n.val < Usize.max) :
    NameInternFrame E E' ∧ NamesKeep E E' ∧ NewCells E E' := by
  obtain ⟨-, hkeys, hnames, hget, -⟩ := record_new_name_spec h
  have hlen := arena_push_len hnames
  refine ⟨⟨⟨by omega, fun hb q => ?_⟩, fun q m hold => ?_, fun hn hk hl => ?_⟩, fun hw => ?_,
    fun hw q m hq hne => ?_⟩
  · rcases hget q with e | ⟨-, -, e⟩
    · exact .inl e
    · exact .inr ⟨n, e, (hidx (by omega)).symm.le⟩
  · rcases hget q with e | ⟨-, e0, -⟩
    · rw [e]; exact hold
    · rw [e0] at hold
      cases Result.ok_injective hold
  · have hroom' : arenaLen E.names < Usize.max := by rw [← hidx hn.bounded]; exact hroom
    obtain ⟨hn', -, hln, -⟩ := arena_push_wf hn hroom' hnames
    obtain ⟨hk', hxk, hlk, -⟩ := arena_push_wf hk (hl ▸ hroom') hkeys
    exact ⟨hn', hk', by rw [hlk, hln, hl], hxk⟩
  · have hroom' : arenaLen E.names < Usize.max := by rw [← hidx hw.bounded]; exact hroom
    obtain ⟨hw', hx, -⟩ := arena_push_wf hw hroom' hnames
    exact ⟨hw', hx⟩
  · rcases hget q with e | ⟨rfl, -, e⟩
    · exact absurd (e.symm.trans hq) hne
    · rw [e] at hq
      cases Result.ok_injective hq
      have hroom' : arenaLen E.names < Usize.max := by rw [← hidx hw.bounded]; exact hroom
      obtain ⟨-, -, -, hcell, -⟩ := arena_push_wf hw hroom' hnames
      rw [hidx hw.bounded]
      exact hcell

private theorem u32_lt_usize_max {n : U32} (h : n < core.num.U32.MAX) : n.val < Usize.max := by
  have h1 : n.val < core.num.U32.MAX.val := h
  have h2 : core.num.U32.MAX.val ≤ Usize.max := by
    rcases System.Platform.numBits_eq with hb | hb <;>
      simp [core.num.U32.MAX, U32.rMax, Usize.max, Usize.numBits, UScalarTy.numBits, hb]
  omega

/-- `str_name_in`'s probe of the compact interning table either finds the text's name, leaving the name tables,
or records the text at the next name. -/
private theorem compactStrNameLoopAll (part : Str)
    (back : Option env.CompactNameIntern → Option env.CompactNameIntern) :
    ∀ decls names nameMap keys nameIntern cache declsLedger namesLedger label undo written
      pre buf track compact hash mask idx tail (out : U32 × env.Environment × String),
      env.Environment.str_name_in_loop part back decls names nameMap keys nameIntern cache
        declsLedger namesLedger label undo written pre buf track compact hash mask idx tail = Result.ok out →
      ∀ E : env.Environment, E.names = names → E.name_keys = keys → E.name_map = nameMap →
        NameInternFrame E out.2.1 ∧ NamesKeep E out.2.1 ∧ NewCells E out.2.1 := by
  partial_induct env.Environment.str_name_in_loop
  intro loop ih decls names nameMap keys nameIntern cache declsLedger namesLedger label undo written
    pre buf track compact hash mask idx tail out h E hN hK hM
  unwind h
  all_goals
    first
    | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h E hN hK hM
    | (cases Result.ok_injective h
       exact interning_of_tables ⟨NameInternFrame.refl _, NamesKeep.refl _, NewCells.refl _⟩
         hN.symm hK.symm hM.symm)
    | (cases Result.ok_injective h
       exact interning_of_tables (record_new_name_all (by assumption)
         (fun hb => (name_index_val (by assumption) (by assumption)).trans
           (arena_len_of_bounded hb (by assumption)))
         (u32_lt_usize_max (Layered.Terms.massert_ok (by assumption)))) hN.symm hK.symm hM.symm)

/-- `Environment::str_name` grows the name tables in either interning mode. -/
private theorem str_name_all {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    NameInternFrame ev ev' ∧ NamesKeep ev ev' ∧ NewCells ev ev' := by
  unfold env.Environment.str_name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.str_name_in core.option.Option.as_mut at run
  cases hc : ev.compact_name_intern with
  | none =>
    simp only [hc, bind_ok] at run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    exact interning_of_tables ⟨intern_name_frame run, intern_name_keep run, intern_name_cells run⟩ rfl rfl rfl
  | some compact =>
    simp only [hc, lift, bind_ok] at run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    exact compactStrNameLoopAll _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run ev rfl rfl rfl

/-- `Environment::str_name` interns a structural name. -/
theorem str_name_interns {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    DeclsKept ev ev' ∧ NamesGrow ev ev' ∧ NamesKeep ev ev' ∧ NewCells ev ev' := by
  obtain ⟨frame, keep, cells⟩ := str_name_all h
  exact ⟨str_name_kept h, frame.grow, keep, cells⟩

private theorem name_loop_all (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = Result.ok res →
      NameInternFrame ev res.2 ∧ NamesKeep ev res.2 ∧ NewCells ev res.2 := by
  partial_induct env.Environment.name_loop
  intro loop ih ev n start i res h
  unwind h
  all_goals
    first
    | (cases Result.ok_injective h
       exact ⟨NameInternFrame.refl _, NamesKeep.refl _, NewCells.refl _⟩)
    | (obtain ⟨f2, k2, c2⟩ := ih _ _ _ _ _ h
       first
       | exact ⟨f2, k2, c2⟩
       | (obtain ⟨f1, k1, c1⟩ := str_name_all (by assumption)
          exact ⟨f1.trans f2, k1.trans k2, NewCells.trans k1 c1 c2 k2⟩))

theorem name_loop_frame (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = Result.ok res → NameInternFrame ev res.2 :=
  fun ev n start i res h => (name_loop_all s bytes ev n start i res h).1

theorem name_frame {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = Result.ok (n, ev')) : NameInternFrame ev ev' := by
  unfold env.Environment.name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | some n0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact NameInternFrame.refl _
  | none =>
    obtain ⟨bytes, _, h⟩ := bind_eq_ok h
    exact name_loop_frame s bytes ev 0#u32 0#usize 0#usize (n, ev') h

theorem name_grow {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = Result.ok (n, ev')) : NamesGrow ev ev' :=
  (name_frame h).grow

theorem name_loop_keep (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = Result.ok res → NamesKeep ev res.2 :=
  fun ev n start i res h => (name_loop_all s bytes ev n start i res h).2.1

theorem name_keep {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = Result.ok (n, ev')) : NamesKeep ev ev' := by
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

theorem name_loop_cells (s : Str) (bytes : Slice U8) :
    ∀ (ev : env.Environment) (n : U32) (start i : Usize) (res : U32 × env.Environment),
      env.Environment.name_loop s ev bytes n start i = Result.ok res → NewCells ev res.2 ∧ NamesKeep ev res.2 :=
  fun ev n start i res h => ⟨(name_loop_all s bytes ev n start i res h).2.2, (name_loop_all s bytes ev n start i res h).2.1⟩

theorem name_cells {ev ev' : env.Environment} {s : Str} {n : U32}
    (h : env.Environment.name ev s = Result.ok (n, ev')) : NewCells ev ev' := by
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
