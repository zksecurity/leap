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

/-- The `Arc::get_mut` contract: the only holder gets the contents and writes back what it is given. -/
def ArcGetMutLaw : Prop :=
  ∀ {T : Type} (x : alloc.sync.Arc T) (o : Option T) (back : Option T → alloc.sync.Arc T),
    alloc.sync.Arc.get_mut alloc.alloc.Global x = ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y)

theorem arc_exclusive_mut_ok (hArc : ArcGetMutLaw) {T : Type} {a : alloc.sync.Arc T} {t : T}
    {back : T → alloc.sync.Arc T} (h : verified_exclusive.arc_exclusive_mut a = ok (t, back)) :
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

/-- The cells of an in-memory arena, in order. -/
def arenaVals {α : Type} (a : verified_arena.Arena α) : List α := a.base.values.val ++ a.tail.val

theorem arenaVals_length {α : Type} {a : verified_arena.Arena α} (hwf : InMemoryArenaWF a) :
    (arenaVals a).length = arenaLen a := by
  simp [arenaVals, arenaLen, hwf.baseLen]

theorem arenaCell_eq_vals {α : Type} {a : verified_arena.Arena α} (hwf : InMemoryArenaWF a) (i : Nat) :
    arenaCell a i = (arenaVals a)[i]? :=
  arenaCell_eq_append hwf i

theorem arena_freeze_vals {α : Type} (hArc : ArcGetMutLaw) {a a' : verified_arena.Arena α}
    (hwf : InMemoryArenaWF a) (h : verified_arena.Arena.freeze a = ok (true, a')) :
    InMemoryArenaWF a' ∧ arenaVals a' = arenaVals a := by
  obtain ⟨hwf', -, -, hcell⟩ := arena_freeze_spec hwf (fun x o back hg => hArc x o back hg) h
  refine ⟨hwf', List.ext_getElem? fun i => ?_⟩
  rw [← arenaCell_eq_vals hwf', ← arenaCell_eq_vals hwf, hcell]

private theorem usize_sub_ok {x y z : Usize} (h : x - y = ok z) : y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have hs := UScalar.sub_equiv x y
  rw [h] at hs
  simp only [Result.match.ok] at hs
  exact ⟨hs.1, by omega⟩

/-- A successful `Arena::truncate` (`verified_arena.rs`) keeps the first `n` cells of an in-memory
arena. -/
theorem arena_truncate_vals {α : Type} (hArc : ArcGetMutLaw) {a a' : verified_arena.Arena α} {n : Usize}
    (hwf : InMemoryArenaWF a) (h : verified_arena.Arena.truncate a n = ok (true, a')) :
    InMemoryArenaWF a' ∧ arenaVals a' = (arenaVals a).take n.val := by
  have hb := hwf.baseLen
  have hbd := hwf.bounded
  unfold verified_arena.Arena.truncate at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok, storage.Base.impl.len] at h
  split at h
  · rename_i hge
    have hge' : a.base.len.val ≤ n.val := by simpa [GE.ge, UScalar.le_equiv] using hge
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hsub := usize_sub_ok hi2
    simp only [alloc.vec.Vec.truncate, bind_ok] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨⟨hwf.unpacked, hb, ?_⟩, ?_⟩
    · simp only [arenaLen, alloc.vec.Vec.from_val, List.length_take] at hbd ⊢
      omega
    · simp only [arenaVals, alloc.vec.Vec.from_val]
      rw [List.take_append, List.take_of_length_le (l := a.base.values.val) (i := n.val) (by omega), hsub.2, hb]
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
          obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          simp only [storage.Base.can_rewind, hwf.unpacked] at hb2
          cases Result.ok_injective hb2
          simp only [↓reduceIte] at h
          obtain ⟨base1, ht, h⟩ := bind_eq_ok h
          simp only [storage.Base.truncate, hwf.unpacked, alloc.vec.Vec.truncate, bind_ok, lift,
            core.cmp.impls.OrdUsize.min] at ht
          cases Result.ok_injective ht
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          rw [hback]
          have hmin : (if n < a.base.len then n else a.base.len) = n := by
            simp only [show n < a.base.len from hlt', ↓reduceIte]
          refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
          · simp only [alloc.vec.Vec.from_val, List.length_take]
            rw [hmin]
            omega
          · simp only [arenaLen, htail] at hbd ⊢
            rw [hmin]
            omega
          · simp only [arenaVals, alloc.vec.Vec.from_val, htail, List.append_nil]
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

/-- The name arenas of one environment are prefixes of another's. -/
def NamesPrefix (e e' : env.Environment) : Prop :=
  arenaVals e.names <+: arenaVals e'.names ∧ arenaVals e.name_keys <+: arenaVals e'.name_keys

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
theorem env_begin_journaled (hArc : ArcGetMutLaw) {ev ev' : env.Environment} {n : Usize}
    {snaps : List env.Environment} (hj : EnvJournaled ev snaps) (hwfN : InMemoryArenaWF ev.names)
    (hwfK : InMemoryArenaWF ev.name_keys) (h : env.Environment.begin_transaction ev = ok (.Ok n, ev')) :
    EnvJournaled ev' (snaps ++ [ev]) ∧ EnvAgrees ev' ev ∧ n.val = arenaLen ev.names ∧
      InMemoryArenaWF ev'.names ∧ InMemoryArenaWF ev'.name_keys ∧ ev'.checking_cache = none := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold env.Environment.begin_transaction at h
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
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
  obtain ⟨md, hmd, h⟩ := bind_eq_ok h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback1⟩ := arc_exclusive_mut_ok hArc hex1
  obtain ⟨mn, hmn, h⟩ := bind_eq_ok h
  obtain ⟨mi, hmi, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨hn, hev⟩ := Prod.mk.inj (Result.ok_injective h)
  cases hn
  obtain ⟨hwfA, hvA⟩ := arena_freeze_vals hArc hwfN hfr
  obtain ⟨hwfA1, hvA1⟩ := arena_freeze_vals hArc hwfK hfr1
  have hD : ev'.decls = md := by rw [← hev, hback]
  have hM : ev'.name_map = mn := by rw [← hev, hback1]
  have hI : ev'.name_intern = mi := by rw [← hev]
  have hN : ev'.names = a := by rw [← hev]
  have hK : ev'.name_keys = a1 := by rw [← hev]
  have hC : ev'.checking_cache = none := by rw [← hev]
  obtain ⟨hjd', hsd, hfd'⟩ := journaled_begin _ _ _ hjd hmd
  obtain ⟨hjn', hsn, hfn'⟩ := journaled_begin _ _ _ hjn hmn
  obtain ⟨hji', hsi, hfi'⟩ := journaled_begin _ _ _ hji hmi
  have hlen : n.val = arenaLen ev.names := by
    rw [arena_len_spec hi, ← arenaVals_length hwfA, hvA, arenaVals_length hwfN]
  have hvN' : arenaVals ev'.names = arenaVals ev.names := by rw [hN, hvA]
  have hvK' : arenaVals ev'.name_keys = arenaVals ev.name_keys := by rw [hK, hvA1]
  unfold EnvJournaled EnvAgrees
  rw [hD, hM, hI, hN, hK]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨hsd, hfd', hsn, hfn', hsi, hfi', hvA, hvA1⟩, ?_, hwfA, hwfA1, hC⟩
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
theorem env_commit_journaled (hArc : ArcGetMutLaw) {ev ev' e0 : env.Environment}
    {snaps : List env.Environment} (hj : EnvJournaled ev (snaps ++ [e0]))
    (h : env.Environment.commit_transaction ev = ok ev') :
    EnvJournaled ev' snaps ∧ EnvAgrees ev' ev ∧ ev'.names = ev.names ∧ ev'.name_keys = ev.name_keys ∧
      ev'.checking_cache = ev.checking_cache := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold env.Environment.commit_transaction at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m, back⟩, hex, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
  obtain ⟨md, hmd, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback1⟩ := arc_exclusive_mut_ok hArc hex1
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
theorem env_rollback_journaled (hArc : ArcGetMutLaw) {ev ev' e0 : env.Environment} {n : Usize}
    {snaps : List env.Environment} (hj : EnvJournaled ev (snaps ++ [e0])) (hwfN : InMemoryArenaWF ev.names)
    (hwfK : InMemoryArenaWF ev.name_keys) (hn : n.val = (arenaVals e0.names).length)
    (hnk : n.val = (arenaVals e0.name_keys).length)
    (h : env.Environment.rollback_transaction ev n = ok ev') :
    EnvJournaled ev' snaps ∧ EnvAgrees ev' e0 ∧ InMemoryArenaWF ev'.names ∧ InMemoryArenaWF ev'.name_keys ∧
      ev'.checking_cache = none := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold env.Environment.rollback_transaction at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, i1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m, back⟩, hex, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
  obtain ⟨md, hmd, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i2, i3⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback1⟩ := arc_exclusive_mut_ok hArc hex1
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
  obtain ⟨hwfA, hvA⟩ := arena_freeze_vals hArc hwfN hfr
  obtain ⟨hwfA1, hvA1⟩ := arena_freeze_vals hArc hwfK hfr1
  obtain ⟨hwfA2, hvA2⟩ := arena_truncate_vals hArc hwfA htr
  obtain ⟨hwfA3, hvA3⟩ := arena_truncate_vals hArc hwfA1 htr1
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

#print axioms env_begin_journaled
#print axioms env_commit_journaled
#print axioms env_rollback_journaled

/-! ### The environment's writers keep the checkpoints -/

theorem arena_push_vals {α : Type} {a a' : verified_arena.Arena α} {v : α}
    (h : verified_arena.Arena.push a v = Result.ok a') : arenaVals a' = arenaVals a ++ [v] := by
  unfold verified_arena.Arena.push at h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  simp only [arenaVals, Leap.Refinement.Models.vec_push_val ht, List.append_assoc]

theorem pairwise_snoc_extend {l : List env.Environment} {x y : env.Environment}
    (h : (l ++ [x]).Pairwise NamesPrefix) (hxy : NamesPrefix x y) : (l ++ [y]).Pairwise NamesPrefix := by
  obtain ⟨hl, -, hlx⟩ := List.pairwise_append.mp h
  refine List.pairwise_append.mpr ⟨hl, List.pairwise_singleton _ _, fun z hz w hw => ?_⟩
  rw [List.mem_singleton] at hw
  subst hw
  obtain ⟨h1, h2⟩ := hlx z hz x (List.mem_singleton_self x)
  exact ⟨h1.trans hxy.1, h2.trans hxy.2⟩

/-- `Environment::insert` (`env.rs:629-645`) keeps the environments at the open checkpoints. -/
theorem env_insert_journaled {ev ev' : env.Environment} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {snaps : List env.Environment}
    (hj : EnvJournaled ev snaps) (hi : env.Environment.insert ev d = Result.ok (r, ev')) :
    EnvJournaled ev' snaps := by
  have hmut : ∀ (ev0 : env.Environment) (m1 m2 : storage.Map U32 (alloc.sync.Arc env.Decl))
      (back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment),
      env.Environment.decls_mut ev0 = Result.ok (m1, back) → ev0.decls = ev.decls → ev0.names = ev.names →
      ev0.name_map = ev.name_map → ev0.name_keys = ev.name_keys → ev0.name_intern = ev.name_intern →
      storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        core.clone.CloneU32 m1 d.name d = Result.ok m2 → EnvJournaled (back m2) snaps := by
    intro ev0 m1 m2 back hdm hd hn hm hk hint hins
    obtain ⟨hm1, hdecls, -, hnames, hmap, hkeys, hint'⟩ := decls_mut_back hdm m2
    rw [hd] at hm1
    subst hm1
    obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
    obtain ⟨hjd', hfd'⟩ := journaled_insert _ _ _ _ lawfulKey_u32 hjd hins
    unfold EnvJournaled
    rw [hdecls, hmap.trans hm, hint'.trans hint]
    exact ⟨hjd', fun e he => (hfd e he).trans hfd'.symm, hjn, hfn, hji, hfi,
      pairwise_snoc_replace hpw (by rw [hnames, hn]) (by rw [hkeys, hk])⟩
  unfold env.Environment.insert env.Environment.insert_arc at hi
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at hi
  split at hi
  · obtain ⟨_, _, hi⟩ := bind_eq_ok hi
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hi)
    exact hj
  obtain ⟨b, -, hi⟩ := bind_eq_ok hi
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hi
    obtain ⟨sp, _, hi⟩ := bind_eq_ok hi
    have hput : ∀ {ev0 : env.Environment},
        env.Environment.put ev0 d = Result.ok ev' →
        ev0.decls = ev.decls → ev0.names = ev.names → ev0.name_map = ev.name_map →
        ev0.name_keys = ev.name_keys → ev0.name_intern = ev.name_intern →
        EnvJournaled ev' snaps := by
      intro ev0 hpu hd hn hm hk hint
      unfold env.Environment.put at hpu
      cases hw : ev0.written with
      | none =>
        rw [hw] at hpu; dsimp only at hpu
        obtain ⟨⟨m1, back⟩, hdm, hpu⟩ := bind_eq_ok hpu
        simp only [lift, alloc.sync.Arc.deref, bind_ok] at hpu
        obtain ⟨m2, hins, hpu⟩ := bind_eq_ok hpu
        cases Result.ok_injective hpu
        exact hmut _ m1 m2 back hdm hd hn hm hk hint hins
      | some w =>
        rw [hw] at hpu; dsimp only at hpu
        simp only [lift, alloc.sync.Arc.deref, bind_ok] at hpu
        obtain ⟨w1, _, hpu⟩ := bind_eq_ok hpu
        obtain ⟨⟨m1, back⟩, hdm, hpu⟩ := bind_eq_ok hpu
        obtain ⟨m2, hins, hpu⟩ := bind_eq_ok hpu
        cases Result.ok_injective hpu
        exact hmut _ m1 m2 back hdm hd hn hm hk hint hins
    split at hi
    · obtain ⟨i, _, hi⟩ := bind_eq_ok hi
      obtain ⟨ev1, hpu, hi⟩ := bind_eq_ok hi
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hi)
      exact hput hpu rfl rfl rfl rfl rfl
    · obtain ⟨ev1, hpu, hi⟩ := bind_eq_ok hi
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hi)
      exact hput hpu rfl rfl rfl rfl rfl
  · simp only [↓reduceIte] at hi
    iterate 6 obtain ⟨_, _, hi⟩ := bind_eq_ok hi
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hi)
    exact hj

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
    (hi : ev.name_intern.undo = none) : EnvJournaled ev [] :=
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
  obtain ⟨a, ha, h1⟩ := bind_eq_ok h
  obtain ⟨a1, -, h2⟩ := bind_eq_ok h1
  obtain ⟨a2, ha2, h3⟩ := bind_eq_ok h2
  obtain ⟨a3, -, h4⟩ := bind_eq_ok h3
  obtain ⟨m, hm, h5⟩ := bind_eq_ok h4
  obtain ⟨o, -, h6⟩ := bind_eq_ok h5
  obtain ⟨ml, -, h7⟩ := bind_eq_ok h6
  obtain ⟨ow, -, h8⟩ := bind_eq_ok h7
  cases Result.ok_injective h8
  unfold alloc.sync.Arc.default at ha ha2
  dsimp only [storage.Map.Insts.CoreDefaultDefault] at ha ha2
  exact ⟨map_default_undo ha, map_default_undo ha2, map_default_undo hm⟩

/-- `Environment::new` (`env.rs:308-315`) has an empty journal. -/
theorem env_new_journaled {ev : env.Environment} (h : env.Environment.new = Result.ok ev) : EnvJournaled ev [] := by
  unfold env.Environment.new at h
  obtain ⟨e, he, h1⟩ := bind_eq_ok h
  obtain ⟨a, -, h2⟩ := bind_eq_ok h1
  obtain ⟨a1, -, h3⟩ := bind_eq_ok h2
  obtain ⟨a2, -, h4⟩ := bind_eq_ok h3
  obtain ⟨m, hm, h5⟩ := bind_eq_ok h4
  obtain ⟨⟨m1, back⟩, hnm, h6⟩ := bind_eq_ok h5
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
  obtain ⟨m2, -, h7⟩ := bind_eq_ok h6
  cases Result.ok_injective h7
  exact name_map_mut_cache hnm m2

/-- An extension of a well-formed in-memory arena extends its cells as a list. -/
theorem arenaVals_prefix_of_extends {α : Type} {a b : verified_arena.Arena α} (hwa : InMemoryArenaWF a)
    (hwb : InMemoryArenaWF b) (hx : ArenaExtends a b) : arenaVals a <+: arenaVals b := by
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

#print axioms env_new_journaled
#print axioms arenaVals_prefix_of_extends

/-- `Environment::intern_name` (`env.rs:450-493`) keeps the environments at the open checkpoints: it
fills the interner through its entry and appends to the name arenas and the name map. -/
theorem intern_name_journaled {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (h : env.Environment.intern_name ev key = Result.ok (n, ev')) : EnvJournaled ev' snaps := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold env.Environment.intern_name at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  obtain ⟨n0, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨e, back⟩, hent, h⟩ := bind_eq_ok h
  obtain ⟨hocc, hvac⟩ := map_entry_journaled _ _ _ _ _ lawfulKey_nameKey hji hent
  cases e with
  | Occupied found =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hji', hfi'⟩ := hocc found _ rfl
    unfold EnvJournaled
    exact ⟨hjd, hfd, hjn, hfn, hji', fun e he => (hfi e he).trans hfi'.symm, pairwise_snoc_replace hpw rfl rfl⟩
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, hwk, hV⟩ := bind_eq_ok h
    obtain ⟨⟨hji1, hfi1⟩, hins_j⟩ := hvac entry key1 entry1 wkb rfl hwk
    obtain ⟨s, hs, h⟩ := bind_eq_ok hV
    cases s with
    | inr p =>
      cases key1 with
      | Root =>
        cases Result.ok_injective hs
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        unfold EnvJournaled
        exact ⟨hjd, hfd, hjn, hfn, hji1, fun e he => (hfi e he).trans hfi1.symm, pairwise_snoc_replace hpw rfl rfl⟩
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
      have fin : ∀ (entry2 : storage.VacantEntry env.NameKey U32) (a : verified_arena.Arena env.NameKey)
          (a2 : verified_arena.Arena (alloc.sync.Arc Str)) (m1 : storage.Map (alloc.sync.Arc Str) U32)
          (nmb : storage.Map (alloc.sync.Arc Str) U32 → env.Environment)
          (m2 : storage.Map (alloc.sync.Arc Str) U32) (v1 v2 : alloc.sync.Arc Str),
          storage.VacantEntry.insert env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
            env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone entry1 n0 =
            Result.ok entry2 →
          verified_arena.Arena.push ev.name_keys key2 = Result.ok a →
          verified_arena.Arena.push ev.names v1 = Result.ok a2 →
          env.Environment.name_map_mut
            { ev with names := a2, name_keys := a, name_intern := back (.Vacant (wkb entry2)), checking_cache := none }
            = Result.ok (m1, nmb) →
          storage.Map.insert (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
            (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
            alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str) m1 v2 n0 = Result.ok m2 →
          EnvJournaled (nmb m2) snaps := by
        intro entry2 a a2 m1 nmb m2 v1 v2 hins ha ha2 hnm hmins
        obtain ⟨hji2, hfi2⟩ := hins_j n0 entry2 hins
        obtain ⟨hm1, hb2⟩ := name_map_mut_eq hnm
        obtain ⟨hmap, hnames, hkeys, hint⟩ := hb2 m2
        have hdec := name_map_mut_decls hnm m2
        subst hm1
        obtain ⟨hjn', hfn'⟩ := journaled_insert _ _ _ _ lawfulKey_arcStr hjn hmins
        unfold EnvJournaled
        rw [hdec, hmap, hint]
        refine ⟨hjd, hfd, hjn', fun e he => (hfn e he).trans hfn'.symm, hji2,
          fun e he => (hfi e he).trans hfi2.symm, pairwise_snoc_extend hpw ⟨?_, ?_⟩⟩
        · rw [hnames]
          exact ⟨[v1], (arena_push_vals ha2).symm⟩
        · rw [hkeys]
          exact ⟨[key2], (arena_push_vals ha).symm⟩
      change (if pre = 0#u32 then _ else _) = Result.ok (n, ev') at h
      split at h
      · obtain ⟨entry2, hins, h⟩ := bind_eq_ok h
        obtain ⟨a, ha, h⟩ := bind_eq_ok h
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
        obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
        obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, hmins, h⟩ := bind_eq_ok h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact fin entry2 a a2 m1 nmb m2 _ _ hins ha ha2 hnm hmins
      · iterate 15 obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨entry2, hins, h⟩ := bind_eq_ok h
        obtain ⟨a, ha, h⟩ := bind_eq_ok h
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
        obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
        obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, hmins, h⟩ := bind_eq_ok h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact fin entry2 a a2 m1 nmb m2 _ _ hins ha ha2 hnm hmins

theorem str_name_journaled {ev ev' : env.Environment} {pre n : U32} {part : Str}
    {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) : EnvJournaled ev' snaps := by
  unfold env.Environment.str_name at h
  obtain ⟨a, -, h⟩ := bind_eq_ok h
  exact intern_name_journaled hj h

theorem num_name_journaled {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) : EnvJournaled ev' snaps := by
  unfold env.Environment.num_name at h
  exact intern_name_journaled hj h

#print axioms env_insert_journaled
#print axioms intern_name_journaled

/-! ### The declaration paths' other writers -/

theorem EnvJournaled.congr {ev ev' : env.Environment} {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (hd : ev'.decls = ev.decls) (hm : ev'.name_map = ev.name_map) (hi : ev'.name_intern = ev.name_intern)
    (hn : ev'.names = ev.names) (hk : ev'.name_keys = ev.name_keys) : EnvJournaled ev' snaps := by
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  unfold EnvJournaled
  rw [hd, hm, hi]
  exact ⟨hjd, hfd, hjn, hfn, hji, hfi, pairwise_snoc_replace hpw (by rw [hn]) (by rw [hk])⟩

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

/-- `inductive::replace` (`inductive.rs:1928-1930`) keeps the environment's journal. -/
theorem inductive_replace_journaled {inp out : parse.Input} {d : env.Decl} {snaps : List env.Environment}
    (hj : EnvJournaled inp.env snaps) (h : inductive.replace inp d = Result.ok out) : EnvJournaled out.env snaps := by
  have hmut : ∀ (ev0 : env.Environment) (m1 m2 : storage.Map U32 (alloc.sync.Arc env.Decl))
      (back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment),
      env.Environment.decls_mut ev0 = Result.ok (m1, back) → ev0.decls = inp.env.decls →
      ev0.names = inp.env.names → ev0.name_map = inp.env.name_map →
      ev0.name_keys = inp.env.name_keys → ev0.name_intern = inp.env.name_intern →
      storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
        core.clone.CloneU32 m1 d.name d = Result.ok m2 → EnvJournaled (back m2) snaps := by
    intro ev0 m1 m2 back hdm hd hn hm hk hint hins
    obtain ⟨hm1, hdecls, -, hnames, hmap, hkeys, hint'⟩ := decls_mut_back hdm m2
    rw [hd] at hm1
    subst hm1
    obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
    obtain ⟨hjd', hfd'⟩ := journaled_insert _ _ _ _ lawfulKey_u32 hjd hins
    unfold EnvJournaled
    rw [hdecls, hmap.trans hm, hint'.trans hint]
    exact ⟨hjd', fun e he => (hfd e he).trans hfd'.symm, hjn, hfn, hji, hfi,
      pairwise_snoc_replace hpw (by rw [hnames, hn]) (by rw [hkeys, hk])⟩
  unfold inductive.replace at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨ev1, hpu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.put at hpu
  cases hw : inp.env.written with
  | none =>
    rw [hw] at hpu; dsimp only at hpu
    obtain ⟨⟨m1, back⟩, hdm, hpu⟩ := bind_eq_ok hpu
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at hpu
    obtain ⟨m2, hins, hpu⟩ := bind_eq_ok hpu
    cases Result.ok_injective hpu
    exact hmut _ m1 m2 back hdm rfl rfl rfl rfl rfl hins
  | some w =>
    rw [hw] at hpu; dsimp only at hpu
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at hpu
    obtain ⟨w1, _, hpu⟩ := bind_eq_ok hpu
    obtain ⟨⟨m1, back⟩, hdm, hpu⟩ := bind_eq_ok hpu
    obtain ⟨m2, hins, hpu⟩ := bind_eq_ok hpu
    cases Result.ok_injective hpu
    exact hmut _ m1 m2 back hdm rfl rfl rfl rfl rfl hins

/-- `Environment::replace_view_declaration` (`env.rs:651-656`) keeps the environment's journal. -/
theorem replace_view_declaration_journaled (hArc : ArcGetMutLaw) {ev ev' : env.Environment}
    {d : alloc.sync.Arc env.Decl} {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (h : env.Environment.replace_view_declaration ev d = Result.ok ev') : EnvJournaled ev' snaps := by
  unfold env.Environment.replace_view_declaration at h
  obtain ⟨_, -, h1⟩ := bind_eq_ok h
  obtain ⟨_, -, h2⟩ := bind_eq_ok h1
  obtain ⟨_, -, h3⟩ := bind_eq_ok h2
  obtain ⟨⟨m, back⟩, hex, h4⟩ := bind_eq_ok h3
  obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
  obtain ⟨d1, hd1, h5⟩ := bind_eq_ok h4
  obtain ⟨m1, hins, h6⟩ := bind_eq_ok h5
  cases Result.ok_injective h6
  obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
  obtain ⟨hjd', hfd'⟩ := journaled_insert _ _ _ _ lawfulKey_u32 hjd hins
  unfold EnvJournaled
  rw [hback]
  exact ⟨hjd', fun e he => (hfd e he).trans hfd'.symm, hjn, hfn, hji, hfi, pairwise_snoc_replace hpw rfl rfl⟩

/-- `inductive::verify_recs`'s removal loop (`inductive.rs:1896-1898`) keeps the declaration map's
journal and flat base. -/
theorem verify_recs_loop1_journaled :
    ∀ (iter : core.slice.iter.Iter U32) (decls : storage.Map U32 (alloc.sync.Arc env.Decl)) out,
      inductive.verify_recs_loop1 iter decls = Result.ok out →
      ∀ snaps : List (MapSnap U32 (alloc.sync.Arc env.Decl)), Journaled decls snaps →
        Journaled out snaps ∧ out.flat = decls.flat := by
  partial_induct inductive.verify_recs_loop1
  intro loop ih iter decls out h snaps hj
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h1
    exact ⟨hj, rfl⟩
  | some n =>
    obtain ⟨⟨b, decls1⟩, hrm, h2⟩ := bind_eq_ok h1
    obtain ⟨hj1, hf1⟩ := journaled_remove _ _ _ _ lawfulKey_u32 hj hrm
    obtain ⟨hj2, hf2⟩ := ih iter1 decls1 out h2 snaps hj1
    exact ⟨hj2, hf2.trans hf1⟩

theorem vec_reserve_eq {α A : Type} {v v' : alloc.vec.Vec α} {n : Usize}
    (h : alloc.vec.Vec.reserve A v n = Result.ok v') : v' = v := by
  unfold alloc.vec.Vec.reserve at h
  obtain ⟨_, -, h1⟩ := bind_eq_ok h
  dsimp only at h1
  split at h1
  · exact (Result.ok_injective h1).symm
  · simp at h1

theorem map_reserve_eq {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K} {SH : storage.StableHash K}
    {m m' : storage.Map K V} {n : Usize} (h : storage.Map.reserve H E SH m n = Result.ok m') : m' = m := by
  unfold storage.Map.reserve std.collections.hash.map.HashMap.reserve at h
  obtain ⟨hm, h1, h2⟩ := bind_eq_ok h
  obtain ⟨_, -, h3⟩ := bind_eq_ok h1
  dsimp only at h3
  split at h3
  · cases Result.ok_injective h3
    exact (Result.ok_injective h2).symm
  · simp at h3

theorem base_reserve_eq {α : Type} {b b' : storage.Base α} {n : Usize}
    (h : storage.Base.reserve b n = Result.ok b') : b' = b := by
  unfold storage.Base.reserve at h
  split at h
  · obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    cases vec_reserve_eq hv
    exact (Result.ok_injective h1).symm
  · obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    cases vec_reserve_eq hv
    rename_i flat1 hf
    cases Result.ok_injective h1
    rw [← hf]

theorem arena_reserve_eq (hArc : ArcGetMutLaw) {α : Type} {a a' : verified_arena.Arena α} {n : Usize}
    (h : verified_arena.Arena.reserve a n = Result.ok a') : a' = a := by
  unfold verified_arena.Arena.reserve at h
  split at h
  · exact (Result.ok_injective h).symm
  · obtain ⟨b, -, h1⟩ := bind_eq_ok h
    split at h1
    · obtain ⟨b1, -, h2⟩ := bind_eq_ok h1
      obtain ⟨b2, -, h3⟩ := bind_eq_ok h2
      split at h3
      · obtain ⟨v, hv, h4⟩ := bind_eq_ok h3
        cases vec_reserve_eq hv
        exact (Result.ok_injective h4).symm
      · split at h3
        · obtain ⟨⟨b3, back⟩, hex, h4⟩ := bind_eq_ok h3
          obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
          obtain ⟨b4, hb4, h5⟩ := bind_eq_ok h4
          cases base_reserve_eq hb4
          cases Result.ok_injective h5
          rw [hback]
        · exact (Result.ok_injective h3).symm
    · exact (Result.ok_injective h1).symm

/-- `Environment::reserve_for_export` (`env.rs:317-328`) only reserves capacity: it keeps the
environment's journal. -/
theorem reserve_for_export_journaled (hArc : ArcGetMutLaw) {ev ev' : env.Environment} {nodes : Usize}
    {snaps : List env.Environment} (hj : EnvJournaled ev snaps)
    (h : env.Environment.reserve_for_export ev nodes = Result.ok ev') : EnvJournaled ev' snaps := by
  unfold env.Environment.reserve_for_export at h
  obtain ⟨i, -, h1⟩ := bind_eq_ok h
  split at h1
  · cases Result.ok_injective h1
    exact hj
  obtain ⟨m, -, h2⟩ := bind_eq_ok h1
  obtain ⟨i1, -, h3⟩ := bind_eq_ok h2
  split at h3
  · cases Result.ok_injective h3
    exact hj
  obtain ⟨i2, -, h4⟩ := bind_eq_ok h3
  obtain ⟨ne, -, h5⟩ := bind_eq_ok h4
  obtain ⟨i3, -, h6⟩ := bind_eq_ok h5
  obtain ⟨de, -, h7⟩ := bind_eq_ok h6
  obtain ⟨a, ha, h8⟩ := bind_eq_ok h7
  obtain ⟨a1, ha1, h9⟩ := bind_eq_ok h8
  obtain ⟨m1, hm1, h10⟩ := bind_eq_ok h9
  obtain ⟨⟨m2, nmb⟩, hnm, h11⟩ := bind_eq_ok h10
  obtain ⟨m3, hm3, h12⟩ := bind_eq_ok h11
  obtain ⟨⟨m4, dmb⟩, hdm, h13⟩ := bind_eq_ok h12
  obtain ⟨m5, hm5, h14⟩ := bind_eq_ok h13
  cases Result.ok_injective h14
  cases arena_reserve_eq hArc ha
  cases arena_reserve_eq hArc ha1
  cases map_reserve_eq hm1
  cases map_reserve_eq hm3
  cases map_reserve_eq hm5
  obtain ⟨hn2, hb2⟩ := name_map_mut_eq hnm
  obtain ⟨hmap, hnames, hkeys, hint⟩ := hb2 m2
  have hdec := name_map_mut_decls hnm m2
  obtain ⟨hm4, hdecls, -, hnames', hmap', hkeys', hint'⟩ := decls_mut_back hdm m4
  refine hj.congr ?_ ?_ ?_ ?_ ?_
  · rw [hdecls, hm4, hdec]
  · rw [hmap', hmap, hn2]
    rfl
  · rw [hint', hint]
  · rw [hnames', hnames]
  · rw [hkeys', hkeys]

#print axioms inductive_replace_journaled
#print axioms replace_view_declaration_journaled
#print axioms verify_recs_loop1_journaled
#print axioms reserve_for_export_journaled

#print axioms str_name_journaled
#print axioms num_name_journaled
#print axioms EnvJournaled.nil
#print axioms EnvJournaled.congr
#print axioms EnvJournaled.decls_write
#print axioms arena_truncate_vals
#print axioms arena_freeze_vals
#print axioms arc_exclusive_mut_ok
#print axioms lawfulKey_nameKey
#print axioms map_default_undo
#print axioms env_default_undo
#print axioms name_map_mut_cache
#print axioms env_new_cache
#print axioms vec_reserve_eq
#print axioms map_reserve_eq
#print axioms base_reserve_eq
#print axioms arena_reserve_eq

end Layered.Check
