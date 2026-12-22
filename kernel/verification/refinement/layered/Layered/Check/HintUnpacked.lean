import Layered.Stateful.Phys
import Layered.Check.EnvBacking
import Layered.Check.Unwind
import Layered.Check.ArcLaw
import Layered.Check.TermsPrivExt
import LeapRefinement.Image.Install

/-! Preservation of `HintBasesUnpacked` across interner, hint-table, and storage push/intern steps,
without depending on `CallFrames`, `Transactions`, or `NativeVerdicts`. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Check Layered.Stateful Layered.Terms

namespace Layered.Check.HintUnpacked

/-- Inserting into an interner keeps its leases and whether its base map is mapped. -/
theorem interner_insert_backing {K V : Type} {hH : core.hash.Hash K} {hE : core.cmp.Eq K}
    {hS : storage.StableHash K} {hC : core.clone.Clone K} {P : storage.PageRecord (K × V)}
    {m m' : verified_interner.Interner K V} {k : K} {v : V}
    (h : verified_interner.Interner.insert hH hE hS hC P m k v = Result.ok m') :
    m'.leases = m.leases ∧ m'.base.flat.isNone = m.base.flat.isNone := by
  unfold verified_interner.Interner.insert at h
  split at h
  · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  · obtain ⟨b, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    split at h
    · split at h
      · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨rfl, rfl⟩
      · obtain ⟨⟨m0, back⟩, hex, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        obtain ⟨m1, hm1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        cases Result.ok_injective h
        unfold verified_exclusive.arc_exclusive_mut at hex
        obtain ⟨⟨o, gb⟩, hgm, hex1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hex
        rcases arcGetMutLaw m.base o gb hgm with ⟨rfl, _⟩ | ⟨rfl, hback⟩
        · obtain ⟨_, hexp, _⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hex1
          simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
        · obtain ⟨⟨t0, eb⟩, hexp, hex2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hex1
          simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hexp
          rcases Prod.mk.inj (Result.ok_injective hexp) with ⟨rfl, rfl⟩
          rcases Prod.mk.inj (Result.ok_injective hex2) with ⟨rfl, rfl⟩
          refine ⟨rfl, ?_⟩
          simp only [hback]
          rw [map_insert_flat hm1]
    · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨rfl, rfl⟩

/-- The parts of an expression storage kept by node pushes and interning. -/
def scopeKey (s : scope_backend.Storage) :=
  ((s.packed.leases, s.packed.base), (s.extra.leases, s.extra.base),
    (s.level_args.leases, s.level_args.base), (s.wide_masks.leases, s.wide_masks.base),
    (s.nats.leases, s.nats.base), (s.strs.leases, s.strs.base),
    (s.byte_arrays.leases, s.byte_arrays.base),
    (s.free_bounds.leases, s.free_bounds.base),
    (s.hints.heads.leases, s.hints.heads.base.flat.isNone),
    (s.hints.previous.leases, s.hints.previous.base.flat.isNone), s.hints.packed, s.base_len)

/-- Close `scopeKey r = scopeKey s` for each return `h : Result.ok x = Result.ok r` of an unwound
call, from the recorded facts of its sub-calls. -/
macro "key_close " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  (simp only [scopeKey, Prod.mk.injEq] at *) <;> simp only [*, and_self]))

theorem termHints_insert_key {th th' : scope_backend.TermHints} {tag id : U32}
    (h : scope_backend.TermHints.insert th tag id = Result.ok th') :
    (th'.heads.leases = th.heads.leases ∧ th'.heads.base.flat.isNone = th.heads.base.flat.isNone) ∧
      (th'.previous.leases = th.previous.leases ∧ th'.previous.base.flat.isNone = th.previous.base.flat.isNone) ∧
      th'.packed = th.packed := by
  unfold scope_backend.TermHints.insert at h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨o, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · obtain ⟨i1, hi1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨interner_insert_backing hi1, ⟨rfl, rfl⟩, rfl⟩
  · obtain ⟨i1, hi1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨interner_insert_backing hi2, interner_insert_backing hi1, rfl⟩

theorem termHints_insert_unpacked {th th' : scope_backend.TermHints} {tag id : U32}
    (h : scope_backend.TermHints.insert th tag id = Result.ok th') :
    HintBasesUnpacked th → HintBasesUnpacked th' :=
  HintBasesUnpacked.of_isNone (termHints_insert_key h).1.2 (termHints_insert_key h).2.1.2

theorem record_free_bound_key {s s' : scope_backend.Storage} {index free : U32}
    (h : scope_backend.Storage.record_free_bound s index free = Result.ok s') : scopeKey s' = scopeKey s := by
  unfold scope_backend.Storage.record_free_bound at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | (unfold scope_backend.Storage.record_free_bound_grow at h
       unwind h
       all_goals (cases Result.ok_injective h; rfl))

theorem storage_free_variable_key {s s' : scope_backend.Storage} {var : U32}
    {o : Option U32} (h : scope_backend.Storage.free_variable s var = Result.ok (o, s')) :
    scopeKey s' = scopeKey s := by
  unfold scope_backend.Storage.free_variable at h
  unwind h using [arena_push_backing, record_free_bound_key]
  all_goals key_close h

theorem pack_and_push_loop_key {mt : scope_backend.Meta} {index : U32}
    {kind : scope_backend.PackedKind} {a b : U32} {pe : Option (Array U32 2#usize)}
    {pnat : Option (alloc.sync.Arc num_bigint.biguint.BigUint)} {pstr : Option (alloc.sync.Arc String)}
    {pBytes : Option (alloc.sync.Arc (alloc.vec.Vec U8))}
    {rng : U16} {u : U32} {pw : Option U64} {us : expr_ast.universe_args.UniverseArgs}
    {sl : Slice U32} {i1 : U16} :
    ∀ (k : Nat) (s s' : scope_backend.Storage) (i : Usize), sl.val.length - i.val = k →
      scope_backend.Storage.pack_and_push_loop s mt index kind a b pe pnat pstr pBytes rng u pw us sl i i1 =
        Result.ok s' → scopeKey s' = scopeKey s
  | 0, s, s', i, hk, h => by
    unfold scope_backend.Storage.pack_and_push_loop at h
    have hn : ¬ i < Slice.len sl := by simp [Slice.len]; scalar_tac
    simp only [hn, ↓reduceIte] at h
    cases Result.ok_injective h
    rfl
  | k + 1, s, s', i, hk, h => by
    unfold scope_backend.Storage.pack_and_push_loop at h
    have hlt : i < Slice.len sl := by simp [Slice.len]; scalar_tac
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h
    obtain ⟨x, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨a1, ha1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      have : i.val + 1 ≤ Usize.max := by have := sl.property; simp [Slice.len] at hlt; scalar_tac
      exact Leap.Refinement.Models.usize_wrapping_add_val i 1#usize (by simpa using this)
    have g := pack_and_push_loop_key k { s with level_args := a1 } s' _ (by rw [hi1]; omega) h
    obtain ⟨hl, hb⟩ := arena_push_backing ha1
    rw [g]
    simp only [scopeKey, hl, hb]

theorem pack_and_push_loop_key' {s : scope_backend.Storage} {mt : scope_backend.Meta}
    {index : U32} {kind : scope_backend.PackedKind} {a b : U32} {pe : Option (Array U32 2#usize)}
    {pnat : Option (alloc.sync.Arc num_bigint.biguint.BigUint)} {pstr : Option (alloc.sync.Arc String)}
    {pBytes : Option (alloc.sync.Arc (alloc.vec.Vec U8))}
    {rng : U16} {u : U32} {pw : Option U64} {us : expr_ast.universe_args.UniverseArgs}
    {sl : Slice U32} {i : Usize} {i1 : U16} {s' : scope_backend.Storage}
    (h : scope_backend.Storage.pack_and_push_loop s mt index kind a b pe pnat pstr pBytes rng u pw us sl i i1 =
      Result.ok s') : scopeKey s' = scopeKey s :=
  pack_and_push_loop_key _ s s' i rfl h

private theorem binWide_key {s : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {pa pb : scope_backend.PackedNode} {combined : U64}
    {p : Option (Option U32) × scope_backend.Storage}
    (h : binWide s kind binder a b pa pb combined = Result.ok (Sum.inr p)) : scopeKey p.2 = scopeKey s := by
  unfold binWide at h
  wind_using h [arena_push_backing, record_free_bound_key]
  all_goals key_close h

private theorem binMask_key {s : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {pa pb : scope_backend.PackedNode} {p : Option (Option U32) × scope_backend.Storage}
    (h : binMask s kind binder a b pa pb = Result.ok (Sum.inr p)) : scopeKey p.2 = scopeKey s := by
  unfold binMask at h
  unwind h
  all_goals first | exact binWide_key h | cases Result.ok_injective h

private theorem binPlan_key {s : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {pa pb : scope_backend.PackedNode} {u : U32} {p : Option (Option U32) × scope_backend.Storage}
    (h : binPlan s kind binder a b pa pb u = Result.ok (Sum.inr p)) : scopeKey p.2 = scopeKey s := by
  unfold binPlan at h
  unwind h
  all_goals cases Result.ok_injective h
  all_goals first | rfl | exact binMask_key ‹_›

private theorem binCommit_key {s : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {pa pb : scope_backend.PackedNode} {u : U32} {r : Option (Option U32) × scope_backend.Storage}
    (h : binCommit s kind binder a b (pa, pb, u) = Result.ok r) : scopeKey r.2 = scopeKey s := by
  unfold binCommit at h
  wind_using h [arena_push_backing, record_free_bound_key]
  all_goals key_close h

theorem push_binary_inline_key {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {a b : U32} {r : Option (Option U32) × scope_backend.Storage}
    (h : scope_backend.Storage.push_binary_inline s kind binder a b = Result.ok r) :
    scopeKey r.2 = scopeKey s := by
  rw [push_binary_inline_split] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨pa, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨pb, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨plan, planEq, h⟩ := bind_eq_ok h
  rcases plan with ⟨pa', pb', u⟩ | p
  · exact binCommit_key h
  · cases Result.ok_injective h
    exact binPlan_key planEq

private theorem tryBound_key {s : scope_backend.Storage} {i : U32} {p : Option (Option U32) × scope_backend.Storage}
    (h : tryBound s i = Result.ok (Sum.inr p)) : scopeKey p.2 = scopeKey s := by
  unfold tryBound at h
  wind_using h [arena_push_backing, record_free_bound_key]
  all_goals cases Result.ok_injective h
  all_goals first | rfl | simp only [scopeKey, *]

private theorem tryConst_key {s : scope_backend.Storage} {leaf : Bool} {n : U32}
    {us : expr_ast.universe_args.UniverseArgs} {p : Option (Option U32) × scope_backend.Storage}
    (h : tryConst s leaf n us = Result.ok (Sum.inr p)) : scopeKey p.2 = scopeKey s := by
  unfold tryConst at h
  wind_using h [arena_push_backing, record_free_bound_key]
  all_goals cases Result.ok_injective h
  all_goals rfl

private theorem tryLetPlan_key {s : scope_backend.Storage} {pt pv pb : scope_backend.PackedNode} {u : U32}
    {p : Option (Option U32) × scope_backend.Storage}
    (h : tryLetPlan s pt pv pb u = Result.ok (Sum.inr p)) : scopeKey p.2 = scopeKey s := by
  unfold tryLetPlan at h
  wind_using h [arena_push_backing, record_free_bound_key]
  all_goals cases Result.ok_injective h
  all_goals rfl

private theorem packed_extra_key {s : scope_backend.Storage}
    {pa : verified_arena.Arena scope_backend.PackedNode} {ex}
    (hp : pa.leases = s.packed.leases ∧ pa.base = s.packed.base)
    (he : ex.leases = s.extra.leases ∧ ex.base = s.extra.base) :
    scopeKey { s with packed := pa, extra := ex } = scopeKey s := by
  simp only [scopeKey, hp.1, hp.2, he.1, he.2]

private theorem tryLetCommit_key {s : scope_backend.Storage} {t v b : U32}
    {q : scope_backend.PackedNode × scope_backend.PackedNode × scope_backend.PackedNode × U32}
    {p : Option (Option U32) × scope_backend.Storage}
    (h : tryLetCommit s t v b q = Result.ok (Sum.inr p)) : scopeKey p.2 = scopeKey s := by
  unfold tryLetCommit at h
  wind_using h [arena_push_backing, record_free_bound_key]
  all_goals subst_pairs; cases Result.ok_injective h
  all_goals first
    | rfl
    | exact packed_extra_key ‹_› ‹_›
    | exact Eq.trans (record_free_bound_key ‹_›) (packed_extra_key ‹_› ‹_›)

private theorem tryProj_key {s : scope_backend.Storage} {n i x : U32} {p : Option (Option U32) × scope_backend.Storage}
    (h : tryProj s n i x = Result.ok (Sum.inr p)) : scopeKey p.2 = scopeKey s := by
  unfold tryProj at h
  wind_using h [arena_push_backing, record_free_bound_key]
  all_goals key_close h

private theorem tryNat_key {s : scope_backend.Storage} {v : alloc.sync.Arc num_bigint.biguint.BigUint}
    {p : Option (Option U32) × scope_backend.Storage}
    (h : tryNat s v = Result.ok (Sum.inr p)) : scopeKey p.2 = scopeKey s := by
  unfold tryNat at h
  wind_using h [arena_push_backing, record_free_bound_key]
  all_goals key_close h

private theorem tryStr_key {s : scope_backend.Storage} {v : alloc.sync.Arc String}
    {p : Option (Option U32) × scope_backend.Storage}
    (h : tryStr s v = Result.ok (Sum.inr p)) : scopeKey p.2 = scopeKey s := by
  unfold tryStr at h
  wind_using h [arena_push_backing, record_free_bound_key]
  all_goals key_close h

private theorem tryByteArray_key {s : scope_backend.Storage} {v : alloc.sync.Arc (alloc.vec.Vec U8)}
    {p : Option (Option U32) × scope_backend.Storage}
    (h : tryByteArray s v = Result.ok (Sum.inr p)) : scopeKey p.2 = scopeKey s := by
  unfold tryByteArray at h
  wind_using h [arena_push_backing, record_free_bound_key]
  all_goals key_close h

private theorem tryLet_key {s : scope_backend.Storage} {t v b : U32} {p : Option (Option U32) × scope_backend.Storage}
    (h : tryLet s t v b = Result.ok (Sum.inr p)) : scopeKey p.2 = scopeKey s := by
  unfold tryLet at h
  unwind h
  all_goals first
    | exact tryLetCommit_key h
    | (cases Result.ok_injective h; exact tryLetPlan_key ‹_›)

private theorem tryCommit_key {s : scope_backend.Storage} {pn : scope_backend.PackedNode}
    {r : Option (Option U32) × scope_backend.Storage}
    (h : tryCommit s pn = Result.ok r) : scopeKey r.2 = scopeKey s := by
  unfold tryCommit at h
  wind_using h [arena_push_backing]
  all_goals key_close h

theorem try_push_inline_key {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {r : Option (Option U32) × scope_backend.Storage}
    (h : scope_backend.Storage.try_push_inline s node leaf = Result.ok r) : scopeKey r.2 = scopeKey s := by
  rw [try_push_inline_split] at h
  obtain ⟨route, routeEq, h⟩ := bind_eq_ok h
  rcases route with pn | p
  · exact tryCommit_key h
  · cases Result.ok_injective h
    cases node
    all_goals dsimp only at routeEq
    case Bound => exact tryBound_key routeEq
    case Free => cases Result.ok_injective routeEq; rfl
    case «Sort» => exact (trySort_inr routeEq).elim
    case Const => exact tryConst_key routeEq
    case Let => exact tryLet_key routeEq
    case Proj => exact tryProj_key routeEq
    case Nat => exact tryNat_key routeEq
    case Str => exact tryStr_key routeEq
    case ByteArray => exact tryByteArray_key routeEq
    all_goals
      obtain ⟨⟨_, _⟩, pushed, routeEq⟩ := bind_eq_ok routeEq
      simp only [Aeneas.Std.uncurry_apply_pair] at routeEq
      cases Result.ok_injective routeEq
      exact push_binary_inline_key pushed

private theorem packPush_key {s : scope_backend.Storage} {mt : scope_backend.Meta} {index : U32}
    {kind : scope_backend.PackedKind} {a b : U32} {pe : Option (Array U32 2#usize)}
    {pl : Option expr_ast.universe_args.UniverseArgs} {pn : Option (alloc.sync.Arc num_bigint.biguint.BigUint)}
    {ps : Option (alloc.sync.Arc String)} {pBytes : Option (alloc.sync.Arc (alloc.vec.Vec U8))}
    {rng : U16} {u : U32} {pw : Option U64} {i1 : U16}
    {r : Option U32 × scope_backend.Storage}
    (h : packPush s mt index kind a b pe pl pn ps pBytes rng (Sum.inl (u, pw, i1)) = Result.ok r) :
    scopeKey r.2 = scopeKey s := by
  unfold packPush at h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨a1, h1, h⟩ := bind_eq_ok h
  obtain ⟨a2, h2, h⟩ := bind_eq_ok h
  obtain ⟨a3, h3, h⟩ := bind_eq_ok h
  obtain ⟨a4, h4, h⟩ := bind_eq_ok h
  obtain ⟨aBytes, hBytes, h⟩ := bind_eq_ok h
  obtain ⟨a5, h5, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨a6, h6, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  have g1 : a1.leases = s.extra.leases ∧ a1.base = s.extra.base := by
    cases pe with | none => cases Result.ok_injective h1; exact ⟨rfl, rfl⟩ | some _ => exact arena_push_backing h1
  have g3 : a3.leases = s.nats.leases ∧ a3.base = s.nats.base := by
    cases pn with | none => cases Result.ok_injective h3; exact ⟨rfl, rfl⟩ | some _ => exact arena_push_backing h3
  have g4 : a4.leases = s.strs.leases ∧ a4.base = s.strs.base := by
    cases ps with | none => cases Result.ok_injective h4; exact ⟨rfl, rfl⟩ | some _ => exact arena_push_backing h4
  have gb : aBytes.leases = s.byte_arrays.leases ∧ aBytes.base = s.byte_arrays.base := by
    cases pBytes with
    | none => cases Result.ok_injective hBytes; exact ⟨rfl, rfl⟩
    | some _ => exact arena_push_backing hBytes
  have g5 : a5.leases = s.wide_masks.leases ∧ a5.base = s.wide_masks.base := by
    cases pw with | none => cases Result.ok_injective h5; exact ⟨rfl, rfl⟩ | some _ => exact arena_push_backing h5
  have g6 := arena_push_backing h6
  have g2 : a2.leases = s.level_args.leases ∧ a2.base = s.level_args.base := by
    cases pl with
    | none => cases Result.ok_injective h2; exact ⟨rfl, rfl⟩
    | some us =>
      obtain ⟨_, _, h2⟩ := bind_eq_ok h2
      obtain ⟨_, _, h2⟩ := bind_eq_ok h2
      obtain ⟨_, pushed, h2⟩ := bind_eq_ok h2
      obtain ⟨_, loop, h2⟩ := bind_eq_ok h2
      cases Result.ok_injective h2
      have gp := arena_push_backing pushed
      have gl := pack_and_push_loop_key' loop
      simp only [scopeKey, Prod.mk.injEq] at gl
      exact ⟨gl.2.2.1.1.trans gp.1, gl.2.2.1.2.trans gp.2⟩
  split at h
  · obtain ⟨_, recorded, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have gr := record_free_bound_key recorded
    rw [gr]
    simp only [scopeKey, g1.1, g1.2, g2.1, g2.2, g3.1, g3.2, g4.1, g4.2, gb.1, gb.2, g5.1, g5.2, g6.1, g6.2]
  · cases Result.ok_injective h
    simp only [scopeKey, g1.1, g1.2, g2.1, g2.2, g3.1, g3.2, g4.1, g4.2, gb.1, gb.2, g5.1, g5.2, g6.1, g6.2]

theorem pack_and_push_key {s : scope_backend.Storage} {node : expr_ast.Node}
    {mt : scope_backend.Meta} {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.pack_and_push s node mt = Result.ok r) : scopeKey r.2 = scopeKey s := by
  rw [pack_and_push_split] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  rcases o with _ | val
  · cases Result.ok_injective h; rfl
  · obtain ⟨plan, planEq, h⟩ := bind_eq_ok h
    rcases plan with ⟨index, kind, a, b, pe, pl, pn, ps, pBytes⟩ | p
    · simp only [Aeneas.Std.uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨range, rangeEq, h⟩ := bind_eq_ok h
      rcases range with ⟨u, pw, i1⟩ | p
      · exact packPush_key h
      · unfold packPush at h
        cases Result.ok_injective h
        rw [packRange_inr rangeEq]
    · cases Result.ok_injective h
      rw [packPlan_inr planEq]

theorem push_node_slow_key {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.push_node_slow s node leaf = Result.ok r) : scopeKey r.2 = scopeKey s := by
  unfold scope_backend.Storage.push_node_slow at h
  wind_using h [pack_and_push_key]
  all_goals first | exact pack_and_push_key h | key_close h

theorem scope_key_hints_unpacked {s s' : scope_backend.Storage} (key : scopeKey s' = scopeKey s) :
    HintBasesUnpacked s.hints → HintBasesUnpacked s'.hints := by
  simp only [scopeKey, Prod.mk.injEq] at key
  obtain ⟨-, -, -, -, -, -, -, -, ⟨-, heads⟩, ⟨-, previous⟩, -, -⟩ := key
  exact HintBasesUnpacked.of_isNone heads previous

theorem storage_try_push_inline_unpacked {s : scope_backend.Storage} {node : expr_ast.Node}
    {leaf : Bool} {out : Option (Option U32) × scope_backend.Storage}
    (call : scope_backend.Storage.try_push_inline s node leaf = Result.ok out) :
    HintBasesUnpacked s.hints → HintBasesUnpacked out.2.hints :=
  scope_key_hints_unpacked (try_push_inline_key call)

theorem storage_push_node_slow_unpacked {s : scope_backend.Storage} {node : expr_ast.Node}
    {leaf : Bool} {out : Option U32 × scope_backend.Storage}
    (call : scope_backend.Storage.push_node_slow s node leaf = Result.ok out) :
    HintBasesUnpacked s.hints → HintBasesUnpacked out.2.hints :=
  scope_key_hints_unpacked (push_node_slow_key call)

theorem storage_node_key {s s' : scope_backend.Storage} {nd : expr_ast.Node}
    {leaf useHints : Bool} {o : Option U32}
    (h : scope_backend.Storage.node s nd leaf useHints = Result.ok (o, s')) :
    scopeKey s' = scopeKey s := by
  unfold scope_backend.Storage.node at h
  wind_using h [try_push_inline_key, push_node_slow_key, termHints_insert_key]
  all_goals first
    | exact storage_free_variable_key h
    | (cases Result.ok_injective h
       first | rfl | assumption | ((simp only [scopeKey, Prod.mk.injEq] at *); simp only [*, and_self]))

theorem interner_remove_exact_backing {K V : Type} {hh : core.hash.Hash K} {he : core.cmp.Eq K}
    {hs : storage.StableHash K} {hc : core.clone.Clone K} {pr : storage.PageRecord (K × V)}
    {I I' : verified_interner.Interner K V} {k : K} {b : Bool}
    (h : verified_interner.Interner.remove_exact hh he hs hc pr I k = Result.ok (b, I')) :
    I'.leases = I.leases ∧ I'.base.flat.isNone = I.base.flat.isNone := by
  unfold verified_interner.Interner.remove_exact at h
  unwind h using [arc_exclusive_mut_eq, map_remove_flat]
  all_goals (cases Result.ok_injective h; simp_all)

theorem termHints_pop_backing {th th' : scope_backend.TermHints} {tag id : U32} {b : Bool}
    (h : scope_backend.TermHints.pop th tag id = Result.ok (b, th')) :
    th'.packed = th.packed ∧ th'.heads.leases = th.heads.leases ∧ th'.previous.leases = th.previous.leases ∧
      (HintBasesUnpacked th → HintBasesUnpacked th') := by
  unfold scope_backend.TermHints.pop at h
  unwind h using [interner_insert_backing, interner_remove_exact_backing]
  all_goals
    cases Result.ok_injective h
    refine ⟨rfl, by simp_all, by simp_all, HintBasesUnpacked.of_isNone ?_ ?_⟩ <;> simp_all

local macro "scope_key_return " h:ident : tactic => `(tactic| (
  subst_pairs
  cases Result.ok_injective $h:ident
  simp_all only [scopeKey, foundStore, stepStore, Prod.mk.injEq, and_self]))

private theorem bound_candidates_key (s : scope_backend.Storage) (i : U32) (hash : U64) (tag : U32)
    (ph : alloc.sync.Arc hint_index.HintIndex) (i1 : U32) (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph i1 hi =
      Result.ok out → scopeKey (foundStore s out) = scopeKey s := by
  partial_induct scope_backend.Storage.intern_bound_loop0_loop0
  intro loop ih iter out h
  wind_using h []
  all_goals first | exact ih _ _ h | scope_key_return h

private theorem bound_candidates_key' {s : scope_backend.Storage} {i : U32} {hash : U64} {tag : U32}
    {ph : alloc.sync.Arc hint_index.HintIndex} {i1 : U32} {hi : hint_index.HintIndex} {iter} {out}
    (h : scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph i1 hi = Result.ok out) :
    scopeKey (foundStore s out) = scopeKey s :=
  bound_candidates_key s i hash tag ph i1 hi iter out h

private theorem binary_candidates_key (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32) (ib : Bool)
    (ph : alloc.sync.Arc hint_index.HintIndex) (nd : expr_ast.Node) (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_binary_loop0_loop0 iter s kind binder tw a b len hash tag ib
      ph nd hi = Result.ok out → scopeKey (foundStore s out) = scopeKey s := by
  partial_induct scope_backend.Storage.intern_binary_loop0_loop0
  intro loop ih iter out h
  wind_using h []
  all_goals first | exact ih _ _ h | scope_key_return h

private theorem binary_candidates_key' {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {len : Usize} {hash : U64} {tag : U32} {ib : Bool}
    {ph : alloc.sync.Arc hint_index.HintIndex} {nd : expr_ast.Node} {hi : hint_index.HintIndex} {iter}
    {out}
    (h : scope_backend.Storage.intern_binary_loop0_loop0 iter s kind binder tw a b len hash tag ib
      ph nd hi = Result.ok out) : scopeKey (foundStore s out) = scopeKey s :=
  binary_candidates_key s kind binder tw a b len hash tag ib ph nd hi iter out h

-- The bound interner unfolds the packed hint and append paths.
private theorem insert_packed_key {s : scope_backend.Storage} {th : scope_backend.TermHints}
    {pa : verified_arena.Arena scope_backend.PackedNode} {wm : verified_arena.Arena U64}
    {tag id : U32} (h : scope_backend.TermHints.insert s.hints tag id = Result.ok th)
    (hp : pa.leases = s.packed.leases ∧ pa.base = s.packed.base)
    (hw : wm.leases = s.wide_masks.leases ∧ wm.base = s.wide_masks.base) :
    scopeKey { s with hints := th, packed := pa, wide_masks := wm } = scopeKey s := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e⟩ := termHints_insert_key h
  simp only [scopeKey, a, b, c, d, e, hp.1, hp.2, hw.1, hw.2]

private theorem insert_bound_key {s : scope_backend.Storage} {th : scope_backend.TermHints}
    {tag id : U32} (h : scope_backend.TermHints.insert s.hints tag id = Result.ok th) :
    scopeKey { s with hints := th } = scopeKey s := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e⟩ := termHints_insert_key h
  simp only [scopeKey, a, b, c, d, e]

private theorem intern_bound_loop0_key (s : scope_backend.Storage) (i : U32) (hash : U64)
    (tag : U32) :
    ∀ next r, scope_backend.Storage.intern_bound_loop0 next s i hash tag = Result.ok r →
      scopeKey r.2 = scopeKey s := by
  partial_induct scope_backend.Storage.intern_bound_loop0
  intro loop ih next r h
  cases next with
  | none =>
    wind_using h [arena_push_backing, push_node_slow_key, bound_candidates_key']
    all_goals subst_pairs; cases Result.ok_injective h
    all_goals first
      | rfl
      | assumption
      | exact insert_packed_key ‹_› ‹_› ⟨rfl, rfl⟩
      | exact insert_packed_key ‹_› ‹_› ‹_›
      | exact Eq.trans (insert_bound_key ‹_›) ‹_›
  | some id =>
    wind_using h [arena_push_backing, push_node_slow_key, termHints_insert_key, bound_candidates_key']
    all_goals first | exact ih _ _ h | (cases Result.ok_injective h; rfl)

private theorem intern_binary_push_key {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {a b : U32} {tag : U32}
    {r : Option U32 × scope_backend.Storage ⊕
      (scope_backend.Storage × scope_backend.PackedKind × Bool × U64 × U32 × U32 × Usize × U64 × U32 × Bool ×
        Option U32) ⊕ U32 × scope_backend.Storage}
    (h : InternBinary.push s binder a b tag kind = Result.ok r) :
    scopeKey (Sum.elim Prod.snd (Sum.elim Prod.fst Prod.snd) r) = scopeKey s ∧ ∀ t, r ≠ Sum.inr (Sum.inl t) := by
  unfold InternBinary.push at h
  wind_using h [push_binary_inline_key, push_node_slow_key, termHints_insert_key]
  all_goals cases Result.ok_injective h
  all_goals refine ⟨?_, fun _ e => nomatch e⟩
  all_goals dsimp only [Sum.elim_inl, Sum.elim_inr]
  all_goals first | assumption | ((simp only [scopeKey, Prod.mk.injEq] at *); simp only [*, and_self])

private theorem intern_binary_fresh_key {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {len : Usize} {hash : U64} {tag : U32} {ib : Bool}
    {r : Option U32 × scope_backend.Storage ⊕
      (scope_backend.Storage × scope_backend.PackedKind × Bool × U64 × U32 × U32 × Usize × U64 × U32 × Bool ×
        Option U32) ⊕ U32 × scope_backend.Storage}
    (h : InternBinary.fresh s kind binder tw a b len hash tag ib = Result.ok r) :
    scopeKey (Sum.elim Prod.snd (Sum.elim Prod.fst Prod.snd) r) = scopeKey s ∧ ∀ t, r ≠ Sum.inr (Sum.inl t) := by
  unfold InternBinary.fresh at h
  obtain ⟨route, routeEq, h⟩ := bind_eq_ok h
  rcases route with _ | p
  · exact intern_binary_push_key h
  · cases Result.ok_injective h
    refine ⟨?_, fun _ e => nomatch e⟩
    unwind routeEq using [binary_candidates_key']
    all_goals
      subst_pairs
      cases Result.ok_injective routeEq
    all_goals
      dsimp only [Sum.elim_inl, Sum.elim_inr, foundStore] at *
      assumption

private theorem intern_binary_chain_key {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {len : Usize} {hash : U64} {tag : U32} {ib : Bool}
    {next : Option U32} {id : U32}
    {r : Option U32 × scope_backend.Storage ⊕
      (scope_backend.Storage × scope_backend.PackedKind × Bool × U64 × U32 × U32 × Usize × U64 × U32 × Bool ×
        Option U32) ⊕ U32 × scope_backend.Storage}
    (h : InternBinary.chain s kind binder tw a b len hash tag ib next id = Result.ok r) :
    Sum.elim Prod.snd (Sum.elim Prod.fst Prod.snd) r = s ∧
      ∀ t, r = Sum.inr (Sum.inl t) → ∃ next', t = (s, kind, binder, tw, a, b, len, hash, tag, ib, next') := by
  unfold InternBinary.chain at h
  unwind h
  all_goals cases Result.ok_injective h
  all_goals refine ⟨rfl, fun _ e => ?_⟩
  all_goals cases e
  all_goals exact ⟨_, rfl⟩

-- The binary interner unfolds both packed and inline node writes.
private theorem intern_binary_loop0_key (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32) (ib : Bool) :
    ∀ next out, scope_backend.Storage.intern_binary_loop0 s kind binder tw a b len hash tag ib next =
      Result.ok out → scopeKey (stepStore out) = scopeKey s := by
  partial_induct scope_backend.Storage.intern_binary_loop0
  intro loop ih next out h
  obtain ⟨step, stepEq, h⟩ := bind_eq_ok h
  cases next with
  | none =>
    obtain ⟨g, settled⟩ := intern_binary_fresh_key
      (stepEq : InternBinary.fresh s kind binder tw a b len hash tag ib = Result.ok step)
    rcases step with p | t | p
    · cases Result.ok_injective h; exact g
    · exact (settled t rfl).elim
    · cases Result.ok_injective h; exact g
  | some id =>
    obtain ⟨same, recur⟩ := intern_binary_chain_key
      (stepEq : InternBinary.chain s kind binder tw a b len hash tag ib (some id) id = Result.ok step)
    rcases step with p | t | p
    · cases Result.ok_injective h; exact congrArg scopeKey same
    · obtain ⟨next', rfl⟩ := recur _ rfl; exact ih _ _ h
    · cases Result.ok_injective h; exact congrArg scopeKey same

private theorem intern_binary_loop0_key' {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {len : Usize} {hash : U64} {tag : U32} {ib : Bool} {next}
    {out}
    (h : scope_backend.Storage.intern_binary_loop0 s kind binder tw a b len hash tag ib next =
      Result.ok out) : scopeKey (stepStore out) = scopeKey s :=
  intern_binary_loop0_key s kind binder tw a b len hash tag ib next out h

theorem intern_bound_key {s : scope_backend.Storage} {i : U32}
    {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.intern_bound s i = Result.ok r) : scopeKey r.2 = scopeKey s := by
  unfold scope_backend.Storage.intern_bound at h
  wind_using h []
  exact intern_bound_loop0_key _ _ _ _ _ _ h

theorem intern_binary_key {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {r : Option U32 × scope_backend.Storage}
    (h : scope_backend.Storage.intern_binary s kind binder tw a b = Result.ok r) : scopeKey r.2 = scopeKey s := by
  unfold scope_backend.Storage.intern_binary at h
  wind_using h [intern_binary_loop0_key']
  all_goals
    subst_pairs
    cases Result.ok_injective h
    first | rfl | assumption

theorem storage_intern_key {s s' : scope_backend.Storage} {sh : scope_store.Shape}
    {o : Option U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s sh = Result.ok (o, s')) :
    scopeKey s' = scopeKey s := by
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at h
  wind_using h []
  all_goals first
    | exact intern_bound_key h
    | exact intern_binary_key h
    | exact storage_node_key h
    | scope_key_return h

/-- Scope-store interning keeps the packed index and preserves unpacked hint bases. -/
theorem storage_intern_hint_backing {s s' : scope_backend.Storage} {shape : scope_store.Shape}
    {out : Option U32}
    (call : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = Result.ok (out, s')) :
    s'.hints.packed = s.hints.packed ∧ (HintBasesUnpacked s.hints → HintBasesUnpacked s'.hints) := by
  have kept := storage_intern_key call
  simp only [scopeKey, Prod.mk.injEq] at kept
  exact ⟨by tauto, HintBasesUnpacked.of_isNone (by tauto) (by tauto)⟩

theorem storage_intern_unpacked {s s' : scope_backend.Storage} {shape : scope_store.Shape}
    {out : Option U32}
    (h : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = Result.ok (out, s')) :
    HintBasesUnpacked s.hints → HintBasesUnpacked s'.hints :=
  (storage_intern_hint_backing h).2

private theorem interner_default_leases_flat {K V : Type} {i : verified_interner.Interner K V}
    (h : verified_interner.Interner.Insts.CoreDefaultDefault.default K V = Result.ok i) :
    i.leases = 0#usize ∧ i.base.flat = none := by
  unfold verified_interner.Interner.Insts.CoreDefaultDefault.default at h
  obtain ⟨m, hm, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, ha, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  simp only [lift, alloc.sync.Arc.new] at ha
  cases Result.ok_injective ha
  cases Result.ok_injective h
  unfold storage.Map.Insts.CoreDefaultDefault.default at hm
  obtain ⟨_, _, hm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hm
  obtain ⟨_, _, hm⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hm
  cases Result.ok_injective hm
  exact ⟨rfl, rfl⟩

/-! ### A new input -/

theorem termHints_clear_unpacked {th th' : scope_backend.TermHints} {n : Usize} {b : Bool}
    (h : scope_backend.TermHints.clear_all_if_above th n = Result.ok (b, th')) :
    HintBasesUnpacked th → HintBasesUnpacked th' := by
  unfold scope_backend.TermHints.clear_all_if_above at h
  simp only [verified_interner.Interner.leased, bind_ok] at h
  unwind h using [interner_default_leases_flat]
  all_goals
    cases Result.ok_injective h
    simp_all [HintBasesUnpacked, alloc.sync.Arc.deref]

end Layered.Check.HintUnpacked
