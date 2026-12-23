import Layered.Terms.MetaCell

/-!
# Writing Packed Metadata (`scope_backend.rs`: `pack_and_push`, `free_variable`, inline writes)

Every path of `Storage::node` that writes a fresh cell encodes the cell's metadata into its packed
fields, a fresh wide-mask slot and the free-bound tail. Each lemma here shows the encoding is exact
(`CellMetaOK`) for the term the node decodes to, and that the base free-bound table and the tail
entries of the older cells stay as they were.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Models

namespace Layered.Terms

/-- The side effects a fresh write has on the metadata side tables, beyond its new cell. -/
structure TailKept (s s' : scope_backend.Storage) : Prop where
  bounds : s'.free_bounds = s.free_bounds
  older : ∀ e, e < termLen s → tailBound s' e = tailBound s e
  base : s'.free_tail.val ≠ [] → s'.free_tail_base.val ≤ termLen s + 1
  shape : s'.free_tail.val ≠ [] →
    (s.free_tail.val ≠ [] ∧ s'.free_tail_base = s.free_tail_base) ∨ s'.free_tail_base.val = termLen s
  tailEnd : (s.free_tail.val ≠ [] → s.free_tail_base.val + s.free_tail.val.length ≤ termLen s) →
    s'.free_tail.val ≠ [] → s'.free_tail_base.val + s'.free_tail.val.length ≤ termLen s + 1
  baseLen : s'.base_len = s.base_len

/-- The tail-shape facts of a fresh write followed by `record_free_bound` at its handle. -/
theorem tailShape_of_record {s S s' : scope_backend.Storage} {index : U32} (hidx : index.val = termLen s)
    (ht : S.free_tail = s.free_tail) (htb : S.free_tail_base = s.free_tail_base)
    (hsh : s'.free_tail.val ≠ [] →
      (S.free_tail.val ≠ [] ∧ s'.free_tail_base = S.free_tail_base) ∨ s'.free_tail_base.val = index.val)
    (hend : (S.free_tail.val ≠ [] → S.free_tail_base.val + S.free_tail.val.length ≤ index.val) →
      s'.free_tail.val ≠ [] → s'.free_tail_base.val + s'.free_tail.val.length ≤ index.val + 1) :
    (s'.free_tail.val ≠ [] →
      (s.free_tail.val ≠ [] ∧ s'.free_tail_base = s.free_tail_base) ∨ s'.free_tail_base.val = termLen s) ∧
    ((s.free_tail.val ≠ [] → s.free_tail_base.val + s.free_tail.val.length ≤ termLen s) →
      s'.free_tail.val ≠ [] → s'.free_tail_base.val + s'.free_tail.val.length ≤ termLen s + 1) := by
  refine ⟨fun hne => ?_, fun hpre hne => ?_⟩
  · rcases hsh hne with ⟨h1, h2⟩ | h2
    · exact .inl ⟨by rw [← ht]; exact h1, by rw [h2, htb]⟩
    · exact .inr (by rw [h2, hidx])
  · have := hend (fun h1 => by rw [ht, htb, hidx]; exact hpre (by rw [← ht]; exact h1)) hne
    rw [hidx] at this
    exact this

/-- The tail effects of writing a cell at `index = termLen s` and then possibly recording its
saturated free bound. -/
theorem tailKept_of_record {s S s' : scope_backend.Storage} {index free : U32} (rec : Bool)
    (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s)
    (hS : S.free_bounds = s.free_bounds ∧ S.free_tail = s.free_tail ∧ S.free_tail_base = s.free_tail_base)
    (hbl : S.base_len = s.base_len)
    (hidx : index.val = termLen s) (hmax : index.val < U32.max) (hnz : free ≠ 0#u32)
    (h : (if rec then scope_backend.Storage.record_free_bound S index free else ok S) = ok s') :
    TailKept s s' ∧ (rec = true → tailBound s' index.val = some free) := by
  obtain ⟨hb, ht, htb⟩ := hS
  cases rec with
  | false =>
    cases Result.ok_injective h
    refine ⟨⟨hb, fun e _ => by simp only [tailBound, ht, htb], fun hne => ?_,
      fun hne => .inl ⟨ht ▸ hne, htb⟩, fun hp hne => by rw [ht, htb]; exact Nat.le_succ_of_le (hp (ht ▸ hne)),
      hbl⟩, by simp⟩
    rw [htb]; have := hbase (ht ▸ hne); omega
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨⟨t, b, rfl⟩, hold, hnew, hle, hsh, hend⟩ := record_free_bound_spec h
      (fun hne => by rw [ht, htb] at *; rw [hidx]; exact hbase hne) hnz hmax
    have hsh' := tailShape_of_record hidx ht htb hsh hend
    refine ⟨⟨by simp [hb], fun e he => ?_, fun _ => by simp only at hle ⊢; omega, hsh'.1, hsh'.2,
      by simp [hbl]⟩, fun _ => hnew⟩
    rw [hold e (by omega)]
    simp only [tailBound, ht, htb]


theorem free_slow_of_tail {s : scope_backend.Storage} {e f : U32} (h : tailBound s e.val = some f) :
    scope_backend.Storage.free_slow s e = ok f := by
  rw [free_slow_eq, h]

private theorem wide_sub_one_val : (U32.wrapping_sub 2147483648#u32 1#u32).val = 2147483647 := by
  rw [U32.wrapping_sub_val_eq, UScalar.size_def]; rfl

/-- The metadata of a fresh cell whose fields come from `meta` through `pack_flags` and the mask
encoding of `pack_and_push` is exact for any term `meta` is exact for. -/
theorem cellMeta_of_encoding {L : verified_arena.Arena level_ast.Univ} {s' : scope_backend.Storage}
    {i : U32} {mt : scope_backend.Meta} {raw : RawTerm} {a b u : U32} {kind : scope_backend.PackedKind}
    {flags : U8} (hmt : MetaExact mt raw)
    (hpoly : mt.polymorphic = false → raw.LevelsOK (LevelClosedA (arenaCell L)))
    (hfl : scope_backend.PackedNode.pack_flags mt.polymorphic mt.free = ok flags)
    (hsat : 127 ≤ mt.free.val → tailBound s' i.val = some mt.free)
    (hwide : mt.short_bound = core.num.U16.MAX → ∃ v1 : U32, v1.val < 2 ^ 31 - 1 ∧
      u = 2147483648#u32 ||| v1 ∧ ∃ lo, scope_backend.Meta.loose mt = ok lo ∧
        arenaCell s'.wide_masks v1.val = some lo)
    (hmask : mt.short_bound ≠ core.num.U16.MAX → ∃ mask, scope_backend.Meta.mask mt = ok mask ∧
      ((mask = scope_backend.ALL_VARIABLES ∧ u = scope_backend.U_ALL) ∨
        (mask.val < 2 ^ 31 ∧ u = UScalar.cast .U32 mask) ∨
        (∃ v1 : U32, v1.val < 2 ^ 31 - 1 ∧ u = 2147483648#u32 ||| v1 ∧
          arenaCell s'.wide_masks v1.val = some mask ∧ 2 ^ 31 ≤ mask.val ∧
          mask ≠ scope_backend.ALL_VARIABLES)))
    (hunary : (kind = .Bound ∨ kind = .Free ∨ kind = .Sort ∨ kind = .Nat ∨ kind = .Str ∨ kind = .ByteArray) → b = 0#u32)
    (hconst : ∀ n, raw = .const n [] → b = 0#u32) :
    CellMetaOK L s' i ⟨a, b, u, kind, flags, mt.short_bound⟩ raw := by
  obtain ⟨fin, fsat, fpoly⟩ := pack_flags_spec hfl
  refine ⟨fun hlt => ?_, fun hns => ?_, fun hne => hmt.sbound hne, fun hm => ?_, fun hne => ?_,
    fun hz => hpoly (fpoly.mp hz), hunary, hconst⟩
  · by_cases hf : mt.free.val < 127
    · exact (fin hf).2.trans hmt.free
    · exact absurd hlt (fsat (by omega))
  · have hf : 127 ≤ mt.free.val := by
      by_contra hf
      exact hns (fin (by omega)).1
    exact ⟨mt.free, free_slow_of_tail (hsat hf), hmt.free, hf⟩
  · obtain ⟨v1, hv1, rfl, lo, hlo, hcell⟩ := hwide hm
    obtain ⟨hw, hl, -⟩ := wide_ref_spec hv1
    have hloEq := hmt.loose_ok hlo
    exact ⟨hw, lo, by rw [hl]; exact hcell, hloEq, hloEq ▸ hmt.lboundGe hm⟩
  · obtain ⟨mask, hmk, hcase⟩ := hmask hne
    have hmp := hmt.mask_ok hmk
    rcases hcase with ⟨-, rfl⟩ | ⟨hlt, rfl⟩ | ⟨v1, hv1, rfl, hcell, hge31, hna'⟩
    · exact .inl rfl
    · obtain ⟨hround, hz⟩ := mask_inline hlt
      exact .inr (.inl ⟨hz, by rw [hround]; exact hmp⟩)
    · obtain ⟨hw, hl, hna⟩ := wide_ref_spec hv1
      exact .inr (.inr ⟨hw, hna, mask, by rw [hl]; exact hcell, hge31, hna', hmp⟩)

/-- A planned unary cell (`Bound`, `Free`, `Sort`, `Nat`, `Str`, `ByteArray`) has `b = 0`; a planned constant is a
`Const` cell. -/
theorem packPlan_const_kind {sc : scope_backend.Storage} {n : U32} {us : expr_ast.universe_args.UniverseArgs}
    {val index : U32} {kind : scope_backend.PackedKind} {a b : U32} {pe : Option (Array U32 2#usize)}
    {pl : Option expr_ast.universe_args.UniverseArgs} {pn : Option (alloc.sync.Arc num_bigint.biguint.BigUint)}
    {ps : Option (alloc.sync.Arc String)}
    {pbArr : Option (alloc.sync.Arc (alloc.vec.Vec U8))}
    (hst : packPlan sc (.Const n us) val = ok (.inl (index, kind, a, b, pe, pl, pn, ps, pbArr))) : kind = .Const := by
  dsimp only [packPlan] at hst
  unwind hst <;> cases Result.ok_injective hst <;> rfl

/-- The planning step of `pack_and_push` leaves `b = 0` in a unary cell. -/
theorem packPlan_unary {sc : scope_backend.Storage} {node : expr_ast.Node} {val index : U32}
    {kind : scope_backend.PackedKind} {a b : U32} {pe : Option (Array U32 2#usize)}
    {pl : Option expr_ast.universe_args.UniverseArgs} {pn : Option (alloc.sync.Arc num_bigint.biguint.BigUint)}
    {ps : Option (alloc.sync.Arc String)}
    {pbArr : Option (alloc.sync.Arc (alloc.vec.Vec U8))}
    (hst : packPlan sc node val = ok (.inl (index, kind, a, b, pe, pl, pn, ps, pbArr))) :
    (kind = .Bound ∨ kind = .Free ∨ kind = .Sort ∨ kind = .Nat ∨ kind = .Str ∨ kind = .ByteArray) → b = 0#u32 := by
  cases node with
  | Const n us =>
    cases packPlan_const_kind hst
    intro hk
    rcases hk with hk | hk | hk | hk | hk | hk <;> cases hk
  | _ =>
    dsimp only [packPlan] at hst
    unwind hst <;> cases Result.ok_injective hst
    first
      | (intro _; rfl)
      | (intro hk; rcases hk with hk | hk | hk | hk | hk | hk <;> cases hk)

/-- The planning step of `pack_and_push` leaves `b = 0` for an empty-argument constant. -/
private theorem packPlan_constEmpty {sc : scope_backend.Storage} {node : expr_ast.Node} {val index : U32}
    {kind : scope_backend.PackedKind} {a b : U32} {pe : Option (Array U32 2#usize)}
    {pl : Option expr_ast.universe_args.UniverseArgs} {pn : Option (alloc.sync.Arc num_bigint.biguint.BigUint)}
    {ps : Option (alloc.sync.Arc String)}
    {pbArr : Option (alloc.sync.Arc (alloc.vec.Vec U8))} {raw : RawTerm}
    (hr : RawOfNode (termCell sc) node raw)
    (hst : packPlan sc node val = ok (.inl (index, kind, a, b, pe, pl, pn, ps, pbArr))) :
    ∀ n, raw = .const n [] → b = 0#u32 := by
  cases node with
  | Const n us =>
    simp only [RawOfNode] at hr
    subst hr
    intro n' hraw
    have hnil : UniverseArgs.toList us = [] := (RawTerm.const.inj hraw).2
    dsimp only [packPlan] at hst
    obtain ⟨sl, hsl, hst⟩ := bind_eq_ok hst
    have hslv := as_slice_val hsl
    obtain ⟨emp, hemp, hst⟩ := bind_eq_ok hst
    simp only [core.slice.Slice.is_empty] at hemp
    cases Result.ok_injective hemp
    obtain ⟨s1, hs1, hst⟩ := bind_eq_ok hst
    cases s1 with
    | inr p => cases Result.ok_injective hst
    | inl t1 =>
      obtain ⟨n1, b1, o1⟩ := t1
      dsimp only at hst
      cases Result.ok_injective hst
      have hz : sl.length = 0 := by
        change sl.val.length = 0
        rw [hslv, hnil]; rfl
      simp only [hz, decide_true, ↓reduceIte] at hs1
      cases Result.ok_injective hs1
      rfl
  | Bound _ | Free _ | «Sort» _ | Nat _ | Str _ | ByteArray _ =>
    simp only [RawOfNode] at hr; subst hr; intro _ h; cases h
  | App _ _ | Lam _ _ | Pi _ _ =>
    obtain ⟨_, _, rfl, -, -⟩ := hr; intro _ h; cases h
  | Let _ _ _ =>
    obtain ⟨_, _, _, rfl, -, -, -⟩ := hr; intro _ h; cases h
  | Proj _ _ _ =>
    obtain ⟨_, rfl, -⟩ := hr; intro _ h; cases h

/-- The range step of `pack_and_push` encodes the mask: a wide slot holds the loose bound, or the mask
is inline, `U_ALL` or in a fresh wide slot. -/
theorem packRange_enc {sc : scope_backend.Storage} {mt : scope_backend.Meta} {rng : U16} {u : U32}
    {pw : Option U64} {i1 : U16} (hwf : TermStoreWF sc) (hs1 : packRange sc mt rng = ok (.inl (u, pw, i1))) :
    (rng = core.num.U16.MAX → ∃ v1 : U32, v1.val = arenaLen sc.wide_masks ∧
      v1.val < 2 ^ 31 - 1 ∧ u = 2147483648#u32 ||| v1 ∧ ∃ lo, scope_backend.Meta.loose mt = ok lo ∧
      pw = some lo) ∧
    (rng ≠ core.num.U16.MAX → ∃ mask, scope_backend.Meta.mask mt = ok mask ∧
      ((mask = scope_backend.ALL_VARIABLES ∧ u = scope_backend.U_ALL ∧ pw = none) ∨
        (mask.val < 2 ^ 31 ∧ u = UScalar.cast .U32 mask ∧ pw = none) ∨
        (∃ v1 : U32, v1.val = arenaLen sc.wide_masks ∧ v1.val < 2 ^ 31 - 1 ∧
          u = 2147483648#u32 ||| v1 ∧ pw = some mask ∧ 2 ^ 31 ≤ mask.val ∧
          mask ≠ scope_backend.ALL_VARIABLES))) := by
  unfold packRange at hs1
  split at hs1
  · rename_i hm
    refine ⟨fun _ => ?_, fun hne => absurd hm hne⟩
    obtain ⟨n, hn, hs1⟩ := bind_eq_ok hs1
    have hnv := arena_len_of_bounded hwf.wide_masks.bounded hn
    obtain ⟨r, hr, hs1⟩ := bind_eq_ok hs1
    obtain ⟨o1, ho1, hs1⟩ := bind_eq_ok hs1
    cases r with
    | Err _ =>
      simp only [core.result.Result.ok] at ho1
      cases Result.ok_injective ho1
      cases Result.ok_injective hs1
    | Ok v1 =>
      simp only [core.result.Result.ok] at ho1
      cases Result.ok_injective ho1
      obtain ⟨hv1, -⟩ := try_from_ok hr
      simp only [wide_bit_eq, lift, bind_ok] at hs1
      split at hs1
      · cases Result.ok_injective hs1
      · rename_i hlt
        have hlt' : ¬ (U32.wrapping_sub 2147483648#u32 1#u32).val ≤ v1.val := hlt
        rw [wide_sub_one_val] at hlt'
        obtain ⟨lo, hlo, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        exact ⟨v1, by rw [hv1, hnv], by omega, rfl, lo, hlo, rfl⟩
  · rename_i hm
    refine ⟨fun hm' => absurd hm' hm, fun _ => ?_⟩
    obtain ⟨mask, hmk, hs1⟩ := bind_eq_ok hs1
    refine ⟨mask, hmk, ?_⟩
    split at hs1
    · rename_i hall
      cases Result.ok_injective hs1
      exact .inl ⟨hall, rfl, rfl⟩
    · rename_i hnall
      simp only [wide_bit_eq, lift, bind_ok] at hs1
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      cases s2 with
      | inr q => cases Result.ok_injective hs1
      | inl q =>
        obtain ⟨i3, o1⟩ := q
        dsimp only at hs1
        cases Result.ok_injective hs1
        split at hs2
        · rename_i hlt
          cases Result.ok_injective hs2
          have hmv : mask.val < 2 ^ 31 := by
            have := (UScalar.lt_equiv _ _).mp hlt
            rw [core.convert.num.FromU64U32.from_val_eq] at this
            simpa using this
          exact .inr (.inl ⟨hmv, rfl, rfl⟩)
        · rename_i hge31
          have hge31' : 2 ^ 31 ≤ mask.val := by
            have hnl : ¬ mask.val < (core.convert.num.FromU64U32.from 2147483648#u32).val := hge31
            rw [core.convert.num.FromU64U32.from_val_eq] at hnl
            have hv : (2147483648#u32 : U32).val = 2 ^ 31 := by decide
            omega
          obtain ⟨n, hn, hs2⟩ := bind_eq_ok hs2
          have hnv := arena_len_of_bounded hwf.wide_masks.bounded hn
          obtain ⟨r, hr, hs2⟩ := bind_eq_ok hs2
          obtain ⟨o2, ho2, hs2⟩ := bind_eq_ok hs2
          cases r with
          | Err _ =>
            simp only [core.result.Result.ok] at ho2
            cases Result.ok_injective ho2
            cases Result.ok_injective hs2
          | Ok v1 =>
            simp only [core.result.Result.ok] at ho2
            cases Result.ok_injective ho2
            obtain ⟨hv1, -⟩ := try_from_ok hr
            simp only at hs2
            split at hs2
            · cases Result.ok_injective hs2
            · rename_i hlt
              have hlt' : ¬ (U32.wrapping_sub 2147483648#u32 1#u32).val ≤ v1.val := hlt
              rw [wide_sub_one_val] at hlt'
              cases Result.ok_injective hs2
              exact .inr (.inr ⟨v1, by rw [hv1, hnv], by omega, rfl, rfl, hge31', hnall⟩)

/-- The pushes of `pack_and_push` keep the free-bound tail and write the packed cell's metadata. -/
theorem packPush_meta {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {mt : scope_backend.Meta} {i index : U32} {kind : scope_backend.PackedKind} {a b : U32}
    {pe : Option (Array U32 2#usize)} {pl : Option expr_ast.universe_args.UniverseArgs}
    {pn : Option (alloc.sync.Arc num_bigint.biguint.BigUint)} {ps : Option (alloc.sync.Arc String)}
    {pbArr : Option (alloc.sync.Arc (alloc.vec.Vec U8))}
    {u : U32} {pw : Option U64} {i1 : U16} {raw : RawTerm} (hwf : TermStoreWF s)
    (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s)
    (hmt : MetaExact mt raw) (hpoly : mt.polymorphic = false → raw.LevelsOK (LevelClosedA (arenaCell L)))
    (hroom : arenaLen s.packed < U32.max) (hi : i.val = termLen s)
    (hunary : (kind = .Bound ∨ kind = .Free ∨ kind = .Sort ∨ kind = .Nat ∨ kind = .Str ∨ kind = .ByteArray) → b = 0#u32)
    (hconst : ∀ n, raw = .const n [] → b = 0#u32)
    (enc : (mt.short_bound = core.num.U16.MAX → ∃ v1 : U32, v1.val = arenaLen s.wide_masks ∧
      v1.val < 2 ^ 31 - 1 ∧ u = 2147483648#u32 ||| v1 ∧ ∃ lo, scope_backend.Meta.loose mt = ok lo ∧
      pw = some lo) ∧
    (mt.short_bound ≠ core.num.U16.MAX → ∃ mask, scope_backend.Meta.mask mt = ok mask ∧
      ((mask = scope_backend.ALL_VARIABLES ∧ u = scope_backend.U_ALL ∧ pw = none) ∨
        (mask.val < 2 ^ 31 ∧ u = UScalar.cast .U32 mask ∧ pw = none) ∨
        (∃ v1 : U32, v1.val = arenaLen s.wide_masks ∧ v1.val < 2 ^ 31 - 1 ∧
          u = 2147483648#u32 ||| v1 ∧ pw = some mask ∧ 2 ^ 31 ≤ mask.val ∧
          mask ≠ scope_backend.ALL_VARIABLES))))
    (h : packPush s mt index kind a b pe pl pn ps pbArr mt.short_bound (.inl (u, pw, i1)) = ok (some i, s')) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  have hwb := hwf.wideMasksBound
  unfold packPush at h
  dsimp only at h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
  obtain ⟨a3, ha3, h⟩ := bind_eq_ok h
  obtain ⟨a4, ha4, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨a5, ha5, h⟩ := bind_eq_ok h
  obtain ⟨flags, hfl, h⟩ := bind_eq_ok h
  obtain ⟨a6, ha6, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  -- the wide-mask table after the write, and its fresh slot
  have hwide5 : ArenaExtends s.wide_masks a5 ∧ ∀ w, pw = some w → arenaCell a5 (arenaLen s.wide_masks) = some w := by
    cases pw with
    | none => cases Result.ok_injective ha5; exact ⟨.refl _, by simp⟩
    | some w =>
      obtain ⟨st, hc, -⟩ := SideStep.push hwf.wide_masks (by omega) ha5
      exact ⟨st.ext, fun q hq => by cases hq; exact hc⟩
  have hcell6 := (arena_push_wf hwf.packed (by omega) ha6).2.2.2.1
  have hfree_sat : (core.convert.num.FromU32U8.from scope_backend.FREE_SAT).val = 127 := by
    rw [core.convert.num.FromU32U8.from_val_eq, free_sat_val]; rfl
  -- the store after the write: possibly with the saturated free bound recorded
  have post : index = i ∧ TailKept s s' ∧ s'.packed = a6 ∧ s'.wide_masks = a5 ∧
      (127 ≤ mt.free.val → tailBound s' index.val = some mt.free) := by
    split at h
    · rename_i hge
      have hge' : 127 ≤ mt.free.val := by
        have := (UScalar.le_equiv _ _).mp hge; omega
      obtain ⟨self1, hrec, h⟩ := bind_eq_ok h
      have hpair := Prod.mk.inj (Result.ok_injective h)
      have hii : index = i := Option.some.inj hpair.1
      have hs1' : self1 = s' := hpair.2
      subst hs1'
      have hidx : index.val = termLen s := by rw [hii, hi]
      have hmax : index.val < U32.max := by rw [hidx]; simp only [termLen]; omega
      have hnz : mt.free ≠ 0#u32 := fun hz => by rw [hz] at hge'; simp at hge'
      obtain ⟨⟨t, b', heq⟩, hold, hnew, hle, hsh, hend⟩ := record_free_bound_spec hrec
        (fun hne => by rw [hidx]; exact hbase hne) hnz hmax
      refine ⟨hii, ⟨by rw [heq], fun e he => by rw [hold e (by omega)]; rfl, fun _ => by omega,
        (tailShape_of_record hidx rfl rfl hsh hend).1, (tailShape_of_record hidx rfl rfl hsh hend).2, by rw [heq]⟩,
        by rw [heq], by rw [heq], fun _ => hnew⟩
    · rename_i hlt
      have hlt' : ¬ 127 ≤ mt.free.val := by
        intro hle; exact hlt ((UScalar.le_equiv _ _).mpr (by omega))
      have hpair := Prod.mk.inj (Result.ok_injective h)
      have hii : index = i := Option.some.inj hpair.1
      have hs1' := hpair.2
      subst hs1'
      refine ⟨hii, ⟨rfl, fun e _ => rfl, fun hne => ?_, fun hne => .inl ⟨hne, rfl⟩,
        fun hp hne => Nat.le_succ_of_le (hp hne), rfl⟩, rfl, rfl, fun hle => absurd hle hlt'⟩
      have := hbase hne
      change s.free_tail_base.val ≤ termLen s + 1
      omega
  obtain ⟨hii, hkept, hp6, hw5, hsat⟩ := post
  rw [hii] at hsat
  refine ⟨hkept, fun p hp => ?_⟩
  rw [hp6, hi, show termLen s = arenaLen s.packed from rfl, hcell6] at hp
  cases hp
  refine cellMeta_of_encoding hmt hpoly hfl hsat (fun hm => ?_) (fun hne => ?_) hunary hconst
  · obtain ⟨v1, hv1, hlt, hu1, lo, hlo, hpw⟩ := enc.1 hm
    exact ⟨v1, hlt, hu1, lo, hlo, by rw [hw5, hv1]; exact hwide5.2 _ hpw⟩
  · obtain ⟨mask, hmk, hcase⟩ := enc.2 hne
    refine ⟨mask, hmk, ?_⟩
    rcases hcase with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨v1, hv1, hlt, hu1, hpw, hge31, hna⟩
    · exact .inl ⟨h1, h2⟩
    · exact .inr (.inl ⟨h1, h2⟩)
    · exact .inr (.inr ⟨v1, hlt, hu1, by rw [hw5, hv1]; exact hwide5.2 _ hpw, hge31, hna⟩)

/-- `Storage::pack_and_push` writes the metadata it is given into the fresh cell. -/
theorem pack_and_push_meta {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {node : expr_ast.Node} {mt : scope_backend.Meta} {i : U32} {raw : RawTerm} (hwf : TermStoreWF s)
    (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s)
    (hr : RawOfNode (termCell s) node raw)
    (hmt : MetaExact mt raw) (hpoly : mt.polymorphic = false → raw.LevelsOK (LevelClosedA (arenaCell L)))
    (h : scope_backend.Storage.pack_and_push s node mt = ok (some i, s')) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  obtain ⟨-, -, -, -, hi, -⟩ := pack_and_push_spec hwf h
  rw [pack_and_push_split] at h
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
  rcases o with _ | val
  · cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨hval, -, hroom⟩ := next_index_some ho
  rw [hlenv] at hval hroom
  dsimp only at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  rcases st with ⟨index, kind, a, b, pe, pl, pn, ps, pbArr⟩ | p
  · dsimp only at h
    obtain ⟨rngv, hrng, h⟩ := bind_eq_ok h
    have hrngv : rngv = mt.short_bound := (Result.ok_injective hrng).symm
    subst hrngv
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    rcases s1 with ⟨u, pw, i1⟩ | q
    · exact packPush_meta hwf hbase hmt hpoly hroom hi (packPlan_unary hst)
        (packPlan_constEmpty hr hst) (packRange_enc hwf hs1) h
    · cases packRange_inr hs1
      cases (Prod.mk.inj (Result.ok_injective h)).1
  · cases packPlan_inr hst
    cases (Prod.mk.inj (Result.ok_injective h)).1

/-- A cell with an empty mask (`u = 0`) and zero loose bound encodes exact metadata for a closed
term without loose indices. -/
theorem cellMeta_closed {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage} {e : U32}
    {a b : U32} {kind : scope_backend.PackedKind} {flags : U8} {raw : RawTerm}
    (hl : raw.looseBound = 0) (ho : ∀ i, ¬ raw.Occurs i)
    (hfree : inlineFree ⟨a, b, 0#u32, kind, flags, 0#u16⟩ < scope_backend.FREE_SAT →
      (inlineFree ⟨a, b, 0#u32, kind, flags, 0#u16⟩).val = raw.freeBound)
    (hsat : ¬ inlineFree ⟨a, b, 0#u32, kind, flags, 0#u16⟩ < scope_backend.FREE_SAT →
      ∃ f : U32, scope_backend.Storage.free_slow s e = ok f ∧ f.val = raw.freeBound ∧ 127 ≤ f.val)
    (hpoly : (flags &&& 1#u8) = 0#u8 → raw.LevelsOK (LevelClosedA (arenaCell L)))
    (hunary : (kind = .Bound ∨ kind = .Free ∨ kind = .Sort ∨ kind = .Nat ∨ kind = .Str ∨ kind = .ByteArray) → b = 0#u32)
    (hconst : ∀ n, raw = .const n [] → b = 0#u32) :
    CellMetaOK L s e ⟨a, b, 0#u32, kind, flags, 0#u16⟩ raw := by
  have hz : (0#u16 : U16) ≠ core.num.U16.MAX := fun he => by
    have := congrArg UScalar.val he
    rw [u16max_val] at this
    cases this
  refine ⟨hfree, hsat, fun _ => by rw [hl]; rfl, fun hm => absurd hm hz, fun _ => ?_, hpoly, hunary, hconst⟩
  refine .inr (.inl ⟨and_wide_zero (by simp), fun _ i => ?_⟩)
  have h0 : (core.convert.num.FromU64U32.from (0#u32 : U32)).val = 0 := by
    rw [core.convert.num.FromU64U32.from_val_eq]; rfl
  rw [h0, Nat.zero_testBit]
  exact ⟨fun h => (by cases h.2), fun h => absurd h (ho i)⟩

/-- `Storage::free_variable` (`scope_backend.rs`): a cache hit leaves the store alone; a fresh
`Free` cell encodes the free bound `var + 1`. -/
theorem free_variable_meta {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {var i : U32} (hwf : TermStoreWF s) (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s)
    (h : scope_backend.Storage.free_variable s var = ok (some i, s')) :
    s' = s ∨ (TailKept s s' ∧ termLen s' = termLen s + 1 ∧ i.val = termLen s ∧
      s'.wide_masks = s.wide_masks ∧
      ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p (.free var)) := by
  unfold scope_backend.Storage.free_variable at h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  cases st with
  | inr q =>
    have hq : q.2 = s := by
      cases o <;> simp only [lift, bind_ok] at hst <;> unwind hst <;>
        cases Result.ok_injective hst
      rfl
    cases Result.ok_injective h
    exact .inl hq
  | inl _ =>
    right
    simp only [lift, bind_ok] at h
    have hadd := U32.checked_add_bv_spec var 1#u32
    split at h
    · rename_i val hval
      rw [hval] at hadd
      obtain ⟨-, hv, -⟩ := hadd
      have hv' : val.val = var.val + 1 := by rw [hv]; rfl
      obtain ⟨len, hlen, h⟩ := bind_eq_ok h
      have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
      obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
      cases o2 with
      | none => cases (Prod.mk.inj (Result.ok_injective h)).1
      | some val1 =>
      obtain ⟨hval1, -, hroom⟩ := next_index_some ho2
      rw [hlenv] at hval1 hroom
      dsimp only at h
      obtain ⟨flags, hfl, h⟩ := bind_eq_ok h
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      have hu := u32_max_le_usize_max
      obtain ⟨-, -, hla, hca, -⟩ := arena_push_wf hwf.packed (by omega) ha
      obtain ⟨fin, fsat, fpoly⟩ := pack_flags_spec hfl
      have hraw : (RawTerm.free var).freeBound = val.val := by
        simp only [RawTerm.freeBound]; omega
      have hcell : ∀ S : scope_backend.Storage, S.packed = a → ∀ p, arenaCell S.packed i.val = some p →
          i = val1 → (127 ≤ val.val → ∃ f : U32, scope_backend.Storage.free_slow S i = ok f ∧
            f.val = val.val ∧ 127 ≤ f.val) → CellMetaOK L S i p (.free var) := by
        intro S hS p hp hii hsat
        subst hii
        rw [hS, hval1, show arenaLen s.packed = arenaLen s.packed from rfl, hca] at hp
        cases hp
        refine cellMeta_closed rfl (fun _ h => h) (fun hlt => ?_) (fun hns => ?_) (fun _ => trivial) (fun _ => rfl) (fun _ h => nomatch h)
        · by_cases hf : val.val < 127
          · exact (fin hf).2.trans hraw.symm
          · exact absurd hlt (fsat (by omega))
        · have hf : 127 ≤ val.val := by
            by_contra hf; exact hns (fin (by omega)).1
          obtain ⟨f, hf1, hf2, hf3⟩ := hsat hf
          exact ⟨f, hf1, hf2.trans hraw.symm, hf3⟩
      split at h
      · rename_i hge
        have hge' : 127 ≤ val.val := by
          have := (UScalar.le_equiv _ _).mp hge
          rw [core.convert.num.FromU32U8.from_val_eq, free_sat_val] at this
          simpa using this
        obtain ⟨self1, hrec, h⟩ := bind_eq_ok h
        obtain ⟨c, -, h⟩ := bind_eq_ok h
        have hpair := Prod.mk.inj (Result.ok_injective h)
        have hii : val1 = i := Option.some.inj hpair.1
        have hs' := hpair.2
        subst hs'
        have hidx : val1.val = termLen s := hval1
        have hnz : val ≠ 0#u32 := fun hz => by rw [hz] at hge'; simp at hge'
        obtain ⟨⟨t, b', heq⟩, hold, hnew, hle, hsh, hend⟩ := record_free_bound_spec hrec
          (fun hne => by rw [hidx]; exact hbase hne) hnz (by rw [hidx]; simp only [termLen]; omega)
        have hp1 : self1.packed = a := by rw [heq]
        refine ⟨⟨by change self1.free_bounds = _; rw [heq], fun e he => (hold e (by omega)).trans rfl,
            fun _ => by change self1.free_tail_base.val ≤ termLen s + 1; omega,
            (tailShape_of_record hidx rfl rfl hsh hend).1, (tailShape_of_record hidx rfl rfl hsh hend).2, by rw [heq]⟩,
          by change arenaLen self1.packed = _; rw [hp1, hla]; rfl, by rw [← hii, hidx],
          by change self1.wide_masks = _; rw [heq], ?_⟩
        intro p hp
        exact hcell _ (by exact hp1) p hp hii.symm (fun _ => ⟨val, free_slow_of_tail (by rw [← hii]; exact hnew),
          rfl, hge'⟩)
      · rename_i hlt
        have hlt' : val.val < 127 := by
          by_contra hle
          apply hlt
          apply (UScalar.le_equiv _ _).mpr
          rw [core.convert.num.FromU32U8.from_val_eq, free_sat_val]
          simp; omega
        obtain ⟨c, -, h⟩ := bind_eq_ok h
        have hpair := Prod.mk.inj (Result.ok_injective h)
        have hii : val1 = i := Option.some.inj hpair.1
        have hs' := hpair.2
        subst hs'
        refine ⟨⟨rfl, fun e _ => rfl, fun hne => ?_, fun hne => .inl ⟨hne, rfl⟩,
          fun hp hne => Nat.le_succ_of_le (hp hne), rfl⟩, by simp only [termLen]; omega,
          by rw [← hii]; exact hval1, rfl, ?_⟩
        · have := hbase hne
          change s.free_tail_base.val ≤ termLen s + 1
          omega
        · intro p hp
          exact hcell _ rfl p hp hii.symm (fun hle => absurd hle (by omega))
    · cases (Prod.mk.inj (Result.ok_injective h)).1

end Layered.Terms
