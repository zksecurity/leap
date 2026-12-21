module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Models.Host
public import LeapRefinement.Terms.MapBacking
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionLifecycle
public import LeapRefinement.Reader.SessionViewBounds

/-!
# Arena Backing Preservation Through `freeze_tables`

Normal-return (`= .ok ...`) preservation of `SessionArenaBackingWF` and `sessionArenaLen` across
`storage.Base.seal`, `storage.Base.share`, `verified_arena.Arena.seal_shared`, and
`env.Environment.freeze_tables`, together with exact sealed-base invariants (`SessionBaseSealedWF`)
and length equalities on the returned bases for downstream `snapshot.thaw.thaw'`.

## Scope and Non-Claims

- Covers all normal returns of `Base.seal`, `Base.share`, `Arena.seal_shared`, and
  `Environment.freeze_tables`, including `freeze_tables` returning `none` after partial mutation
  (where `e'.names` was already frozen and sealed before `e.name_keys.seal_shared` returned `none`,
  while `e'.name_keys = e.name_keys` still holds unconditionally on every `none` return).
- `Base.seal` needs no `w64` hypothesis: `b.len.hBounds` bounds the limb/tail length sums on every
  platform via `Leap.Refinement.Models.usize_wrapping_add_val`.
- `Arena.seal_shared` and `Environment.freeze_tables` take `w64` and `sessionArenaLen < 2 ^ 64` to
  match and reuse `SessionViewBounds.arena_freeze_backing_wf`,
  `SessionLifecycle.session_arena_freeze_len_eq`, and `SessionLifecycle.base_append_spec_sl`
  (the width-dependent bound `sessionArenaLen a < 2 ^ System.Platform.numBits` suffices for
  `Base.append`, and refusal paths need no length bound).
- Does not claim `SessionArenaWF` (lower-bound lookup existence through `chunks`/`pages`),
  `SessionArenaFlatOK`, `storage.Map` clone value bounds, `FrozenViewsBounded`, termination, or
  implementation of `snapshot.thaw.{freeze_within,thaw',from_image}` or bootstrap replay.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Base backing and sealed-base predicates -/

/-- Upper-bound backing invariant for a `Kernel.storage.Base T`: stored backing entries never
extend past the logical length `b.len`. Matches `SessionArenaBackingWF` via
`SessionArenaBackingWF a ↔ SessionBaseBackingWF a.base.deref`. -/
def SessionBaseBackingWF {T : Type _} (b : Kernel.storage.Base T) : Prop :=
  match b.flat with
  | none => b.values.val.length ≤ b.len.val
  | some fl =>
    b.values.val = [] ∧
    fl.sealed_len.val + fl.tail.val.length ≤ b.len.val

/-- Sealed flat backing invariant for a `Kernel.storage.Base T` produced by `Base.seal`,
`Base.share` (on a sealed/flat base), `Base.from_packed`, `Arena.seal_shared`, or
`Environment.freeze_tables`: `values` is empty, `flat = some fl` with empty `fl.tail`, and
`fl.sealed_len.val ≤ b.len.val`. Requiring `flat = some _` ensures `Base.share` preserves `b.len`. -/
def SessionBaseSealedWF {T : Type _} (b : Kernel.storage.Base T) : Prop :=
  b.values.val = [] ∧
  ∃ fl, b.flat = some fl ∧ fl.tail.val = [] ∧ fl.sealed_len.val ≤ b.len.val

theorem sessionArenaBackingWF_iff_base {T : Type _} (a : Kernel.verified_arena.Arena T) :
    SessionArenaBackingWF a ↔ SessionBaseBackingWF a.base.deref :=
  Iff.rfl

theorem sessionBaseSealedWF_to_backing {T : Type _} {b : Kernel.storage.Base T}
    (hs : SessionBaseSealedWF b) :
    SessionBaseBackingWF b := by
  rcases hs with ⟨hv, fl, hf, htail, hle⟩
  unfold SessionBaseBackingWF
  rw [hf]
  exact ⟨hv, by simp [htail, hle]⟩

/-! ## Private helpers -/

private theorem if_eq_ok_sfb {P : Prop} [Decidable P] {α : Type _} {t e : Result α} {r : α}
    (h : (if P then t else e) = .ok r) :
    (P ∧ t = .ok r) ∨ (¬ P ∧ e = .ok r) := by
  by_cases hp : P
  · left; simp only [ite_eq_left hp] at h; exact ⟨hp, h⟩
  · right; simp only [ite_eq_right hp] at h; exact ⟨hp, h⟩

private theorem vec_len_val_sfb {T : Type _} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.len v).val = v.val.length := by
  simp [alloc.vec.Vec.len, Usize.ofNatCore, UScalar.ofNatCore_val_eq]

private theorem massert_eq_ok_sfb {b : Bool} {u : Unit} (h : massert b = .ok u) :
    b = true := by
  cases b
  · simp [massert] at h
  · rfl

private theorem usize_le_max_sfb (u : Std.Usize) : u.val ≤ Usize.max := by
  scalar_tac

private theorem usize_eq_of_val_eq_sfb {a b : Std.Usize} (h : a.val = b.val) : a = b := by
  cases a with
  | mk bv1 =>
    cases b with
    | mk bv2 =>
      congr 1
      exact BitVec.eq_of_toNat_eq h

private theorem usize_eq_zero_of_not_gt_sfb {u : Std.Usize} (h : ¬ (u > 0#usize)) :
    u = 0#usize := by
  apply usize_eq_of_val_eq_sfb
  simp only [gt_iff_lt, UScalar.lt_equiv] at h
  change ¬ (0 < u.val) at h
  change u.val = 0
  omega

private theorem arena_freeze_true_tail_nil_sfb (w64 : System.Platform.numBits = 64) {T : Type}
    {a a' : Kernel.verified_arena.Arena T}
    (hlen : sessionArenaLen a < 2 ^ 64)
    (h : Kernel.verified_arena.Arena.freeze a = .ok (true, a')) :
    a'.tail.val = [] ∧ a'.private = a.private ∧ a'.leases = a.leases := by
  unfold Kernel.verified_arena.Arena.freeze at h
  rcases bind_eq_ok h with ⟨isEmp, hisEmp, h⟩
  simp only [alloc.vec.Vec.is_empty] at hisEmp
  cases Result.ok_injective hisEmp
  rcases if_eq_ok_sfb h with ⟨hEmp, h⟩ | ⟨_, h⟩
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨List.isEmpty_iff.mp hEmp, rfl, rfl⟩
  · rcases if_eq_ok_sfb h with ⟨_, h⟩ | ⟨_, h⟩
    · cases (Prod.mk.inj (Result.ok_injective h)).1
    · rcases if_eq_ok_sfb h with ⟨_, h⟩ | ⟨_, h⟩
      · cases (Prod.mk.inj (Result.ok_injective h)).1
      · rcases bind_eq_ok h with ⟨⟨base0, back⟩, hmut, h⟩
        rcases bind_eq_ok h with ⟨⟨b1, v1⟩, happ, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        rcases Leap.Refinement.Terms.arc_exclusive_mut_eq hmut with ⟨rfl, _⟩
        have hbound : a.base.len.val + a.tail.val.length < 2 ^ 64 := by
          simpa [sessionArenaLen, alloc.sync.Arc.deref] using hlen
        rcases base_append_spec_sl w64 hbound happ with ⟨_, hv1, _⟩
        exact ⟨hv1, rfl, rfl⟩

private theorem arena_freeze_false_of_guards_sfb {T : Type}
    {a a' : Kernel.verified_arena.Arena T}
    (hPriv : a.private = false) (hLeases : ¬ (a.leases > 0#usize))
    (h : Kernel.verified_arena.Arena.freeze a = .ok (false, a')) : False := by
  unfold Kernel.verified_arena.Arena.freeze at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases if_eq_ok_sfb h with ⟨_, h⟩ | ⟨_, h⟩
  · cases (Prod.mk.inj (Result.ok_injective h)).1
  · rcases if_eq_ok_sfb h with ⟨hp, _⟩ | ⟨_, h⟩
    · simp [hPriv] at hp
    · rcases if_eq_ok_sfb h with ⟨hl, _⟩ | ⟨_, h⟩
      · exact hLeases hl
      · rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
        cases (Prod.mk.inj (Result.ok_injective h)).1

/-! ## `storage.Base.seal` and `storage.Base.share` -/

/-- `storage.Base.seal` upgrades any `SessionBaseBackingWF` base to `SessionBaseSealedWF` while
preserving `b.len` and recording the exact resulting `sealed_len` (no `w64` needed: `b.len.hBounds`
bounds the addition on every platform). -/
theorem storage_base_seal_spec {T : Type _}
    {b b' : Kernel.storage.Base T}
    (hb : SessionBaseBackingWF b)
    (h : Kernel.storage.Base.seal b = .ok b') :
    SessionBaseSealedWF b' ∧
    b'.len = b.len ∧
    (b.flat = none →
      ∃ fl', b'.flat = some fl' ∧
        fl'.prefix_len = 0#usize ∧
        fl'.sealed_len.val = b.values.val.length ∧
        fl'.tail.val = []) ∧
    (∀ fl, b.flat = some fl →
      ∃ fl', b'.flat = some fl' ∧
        fl'.prefix_len = fl.prefix_len ∧
        fl'.sealed_len.val = fl.sealed_len.val + fl.tail.val.length ∧
        fl'.tail.val = []) := by
  unfold Kernel.storage.Base.seal at h
  unfold SessionBaseBackingWF at hb
  cases hf : b.flat with
  | none =>
    simp only [hf] at hb h
    simp only [core.option.Option.get_or_insert_with, core.option.Option.unwrap_or_else,
      Kernel.storage.Base.seal.closure.Insts.CoreOpsFunctionFnOnceTupleFlat.call_once,
      Std.bind_ok] at h
    rcases bind_eq_ok h with ⟨isEmp, hisEmp, h⟩
    simp only [alloc.vec.Vec.is_empty] at hisEmp
    cases Result.ok_injective hisEmp
    rcases bind_eq_ok h with ⟨⟨v, flat2⟩, hvf, h⟩
    have hv_spec : v.val = [] ∧ flat2.prefix_len = 0#usize ∧
        flat2.sealed_len.val = b.values.val.length ∧ flat2.tail.val = [] := by
      rcases if_eq_ok_sfb hvf with ⟨hEmp, hvf⟩ | ⟨_, hvf⟩
      · have hnil : b.values.val = [] := List.isEmpty_iff.mp hEmp
        rcases Prod.mk.inj (Result.ok_injective hvf) with ⟨rfl, rfl⟩
        refine ⟨hnil, rfl, ?_, rfl⟩
        simp [hnil]
      · simp only [core.mem.take,
          alloc.vec.Vec.Insts.CoreDefaultDefault.default, lift, Std.bind_ok] at hvf
        rcases bind_eq_ok hvf with ⟨v2, _, hvf⟩
        rcases Prod.mk.inj (Result.ok_injective hvf) with ⟨rfl, rfl⟩
        have hlen_val : (alloc.vec.Vec.len b.values).val = b.values.val.length :=
          vec_len_val_sfb b.values
        have hfit : (0#usize).val + (alloc.vec.Vec.len b.values).val ≤ Usize.max := by
          have hbnd : b.len.val ≤ Usize.max := usize_le_max_sfb b.len
          change 0 + (alloc.vec.Vec.len b.values).val ≤ Usize.max
          omega
        have hadd := Leap.Refinement.Models.usize_wrapping_add_val 0#usize
          (alloc.vec.Vec.len b.values) hfit
        refine ⟨rfl, rfl, ?_, rfl⟩
        change (Usize.wrapping_add 0#usize (alloc.vec.Vec.len b.values)).val = b.values.val.length
        rw [hadd, hlen_val]
        simp
    rcases hv_spec with ⟨hv_nil, hpre, hseal, htail_nil⟩
    rcases bind_eq_ok h with ⟨isEmp1, hisEmp1, h⟩
    simp only [alloc.vec.Vec.is_empty] at hisEmp1
    cases Result.ok_injective hisEmp1
    have hEmp1 : flat2.tail.val.isEmpty = true := List.isEmpty_iff.mpr htail_nil
    rw [ite_eq_left hEmp1] at h
    cases Result.ok_injective h
    refine ⟨⟨hv_nil, flat2, rfl, htail_nil, by dsimp only; omega⟩, rfl, ?_, ?_⟩
    · intro _
      exact ⟨flat2, rfl, hpre, hseal, htail_nil⟩
    · intro fl hfl; cases hfl
  | some fl =>
    simp only [hf] at hb h
    rcases hb with ⟨hv_nil, hle⟩
    simp only [core.option.Option.get_or_insert_with, core.option.Option.unwrap_or_else,
      Std.bind_ok] at h
    rcases bind_eq_ok h with ⟨isEmp, hisEmp, h⟩
    simp only [alloc.vec.Vec.is_empty] at hisEmp
    cases Result.ok_injective hisEmp
    have hEmp : b.values.val.isEmpty = true := List.isEmpty_iff.mpr hv_nil
    rw [ite_eq_left hEmp] at h
    simp only [Std.bind_ok] at h
    rcases bind_eq_ok h with ⟨isEmp1, hisEmp1, h⟩
    simp only [alloc.vec.Vec.is_empty] at hisEmp1
    cases Result.ok_injective hisEmp1
    rcases if_eq_ok_sfb h with ⟨hEmp1, h⟩ | ⟨_, h⟩
    · have htail_nil : fl.tail.val = [] := List.isEmpty_iff.mp hEmp1
      cases Result.ok_injective h
      refine ⟨⟨hv_nil, fl, rfl, htail_nil, by simp [htail_nil] at hle; exact hle⟩, rfl, ?_, ?_⟩
      · intro hnone; cases hnone
      · intro fl0 hfl0
        cases Option.some.inj hfl0
        exact ⟨fl, rfl, rfl, by simp [htail_nil], htail_nil⟩
    · simp only [core.mem.take,
        alloc.vec.Vec.Insts.CoreDefaultDefault.default, lift, Std.bind_ok] at h
      rcases bind_eq_ok h with ⟨v2, _, h⟩
      cases Result.ok_injective h
      have hlen_val : (alloc.vec.Vec.len fl.tail).val = fl.tail.val.length :=
        vec_len_val_sfb fl.tail
      have hfit : fl.sealed_len.val + (alloc.vec.Vec.len fl.tail).val ≤ Usize.max := by
        have hbnd : b.len.val ≤ Usize.max := usize_le_max_sfb b.len
        omega
      have hadd := Leap.Refinement.Models.usize_wrapping_add_val fl.sealed_len
        (alloc.vec.Vec.len fl.tail) hfit
      have hseal :
          (Std.Usize.wrapping_add fl.sealed_len (alloc.vec.Vec.len fl.tail)).val =
            fl.sealed_len.val + fl.tail.val.length := by
        rw [hadd, hlen_val]
      refine ⟨⟨hv_nil, _, rfl, rfl, by dsimp only; omega⟩, rfl, ?_, ?_⟩
      · intro hnone; cases hnone
      · intro fl0 hfl0
        cases Option.some.inj hfl0
        exact ⟨_, rfl, rfl, hseal, rfl⟩

/-- Private general `storage.Base.share` backing lemma under `SessionBaseBackingWF`: preserves
`SessionBaseBackingWF` and `values = []` on both branches, zeroes `.len` when `b.flat = none`,
and preserves `.len`, `prefix_len`, and `sealed_len` when `b.flat = some fl`. -/
private theorem storage_base_share_backing_wf {T : Type _}
    {b b' : Kernel.storage.Base T}
    (hb : SessionBaseBackingWF b)
    (h : Kernel.storage.Base.share b = .ok b') :
    SessionBaseBackingWF b' ∧
    b'.values.val = [] ∧
    ((b.flat = none ∧ b'.flat = none ∧ b'.len = 0#usize) ∨
     (∃ fl fl', b.flat = some fl ∧ b'.flat = some fl' ∧
       b'.len = b.len ∧ fl'.prefix_len = fl.prefix_len ∧
       fl'.sealed_len = fl.sealed_len ∧ fl'.tail.val = [])) := by
  unfold Kernel.storage.Base.share at h
  rcases bind_eq_ok h with ⟨isEmp, hisEmp, h⟩
  simp only [alloc.vec.Vec.is_empty] at hisEmp
  cases Result.ok_injective hisEmp
  rcases bind_eq_ok h with ⟨_, hma, h⟩
  have _ := List.isEmpty_iff.mp (massert_eq_ok_sfb hma)
  cases hf : b.flat with
  | none =>
    simp only [hf] at h
    unfold Kernel.storage.Base.new at h
    cases Result.ok_injective h
    exact ⟨by simp [SessionBaseBackingWF], rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | some fl =>
    unfold SessionBaseBackingWF at hb
    simp only [hf] at hb h
    rcases hb with ⟨_, hle⟩
    rcases bind_eq_ok h with ⟨isEmp1, hisEmp1, h⟩
    simp only [alloc.vec.Vec.is_empty] at hisEmp1
    cases Result.ok_injective hisEmp1
    rcases bind_eq_ok h with ⟨_, hma1, h⟩
    have htail_nil : fl.tail.val = [] := List.isEmpty_iff.mp (massert_eq_ok_sfb hma1)
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    cases Result.ok_injective h
    have hle' : fl.sealed_len.val ≤ b.len.val := by simp [htail_nil] at hle; exact hle
    exact ⟨by simp [SessionBaseBackingWF, hle'], rfl,
      .inr ⟨fl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- On a `SessionBaseSealedWF` base (`b.flat = some _`), `storage.Base.share` preserves
`SessionBaseSealedWF`, `b.len`, `prefix_len`, and `sealed_len`. -/
theorem storage_base_share_sealed_wf {T : Type _}
    {b b' : Kernel.storage.Base T}
    (hs : SessionBaseSealedWF b)
    (h : Kernel.storage.Base.share b = .ok b') :
    SessionBaseSealedWF b' ∧
    b'.len = b.len ∧
    (∀ fl, b.flat = some fl →
      ∃ fl', b'.flat = some fl' ∧
        fl'.prefix_len = fl.prefix_len ∧
        fl'.sealed_len = fl.sealed_len ∧
        fl'.tail.val = []) := by
  have hb := sessionBaseSealedWF_to_backing hs
  rcases storage_base_share_backing_wf hb h with ⟨_, hv', hdisj⟩
  rcases hs with ⟨_, fl0, hfl0, _, hle0⟩
  rcases hdisj with ⟨hnone, _, _⟩ | ⟨fl, fl', hfl, hfl', hlen, hpre, hseal, htail'⟩
  · rw [hfl0] at hnone; cases hnone
  · rw [hfl0] at hfl
    cases Option.some.inj hfl
    refine ⟨⟨hv', fl', hfl', htail', by rw [hseal, hlen]; exact hle0⟩, hlen, ?_⟩
    intro fl1 hfl1
    rw [hfl0] at hfl1
    cases Option.some.inj hfl1
    exact ⟨fl', hfl', hpre, hseal, htail'⟩

/-! ## `verified_arena.Arena.seal_shared` -/

/-- `verified_arena.Arena.seal_shared` preserves `SessionArenaBackingWF` and `sessionArenaLen` on
the parent arena across all normal returns (assuming `w64` and `sessionArenaLen a < 2 ^ 64` for
`Arena.freeze`). On `none` the arena is unchanged; on `some shared`, both the parent arena's base
and `shared` satisfy `SessionBaseSealedWF` with length equal to `sessionArenaLen a`. -/
theorem verified_arena_seal_shared_backing_wf (w64 : System.Platform.numBits = 64) {T : Type}
    {a a' : Kernel.verified_arena.Arena T} {o : Option (Kernel.storage.Base T)}
    (hlen : sessionArenaLen a < 2 ^ 64)
    (hb : SessionArenaBackingWF a)
    (h : Kernel.verified_arena.Arena.seal_shared a = .ok (o, a')) :
    SessionArenaBackingWF a' ∧
    sessionArenaLen a' = sessionArenaLen a ∧
    (o = none → a' = a) ∧
    (∀ shared, o = some shared →
      SessionBaseSealedWF a'.base.deref ∧
      a'.tail.val = [] ∧
      a'.base.deref.len.val = sessionArenaLen a ∧
      a'.private = false ∧
      a'.leases = 0#usize ∧
      SessionBaseSealedWF shared ∧
      shared.len = a'.base.deref.len ∧
      shared.len.val = sessionArenaLen a) := by
  unfold Kernel.verified_arena.Arena.seal_shared at h
  rcases if_eq_ok_sfb h with ⟨_, h⟩ | ⟨hPriv, h⟩
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨hb, rfl, fun _ => rfl, fun _ hs => by cases hs⟩
  · have hPrivF : a.private = false := Bool.eq_false_iff.mpr hPriv
    rcases if_eq_ok_sfb h with ⟨_, h⟩ | ⟨hLeases, h⟩
    · rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨hb, rfl, fun _ => rfl, fun _ hs => by cases hs⟩
    · have hLeases0 : a.leases = 0#usize := usize_eq_zero_of_not_gt_sfb hLeases
      rcases bind_eq_ok h with ⟨⟨froze, a1⟩, hfr, h⟩
      cases froze with
      | false =>
        exact False.elim (arena_freeze_false_of_guards_sfb hPrivF hLeases hfr)
      | true =>
        dsimp only at h
        have hb1 : SessionArenaBackingWF a1 := arena_freeze_backing_wf w64 hlen hb hfr
        have hlen1 : sessionArenaLen a1 = sessionArenaLen a :=
          session_arena_freeze_len_eq w64 hlen hfr
        rcases arena_freeze_true_tail_nil_sfb w64 hlen hfr with ⟨htail1, hpriv1, hleases1⟩
        rcases bind_eq_ok h with ⟨⟨base0, back⟩, hmut, h⟩
        rcases bind_eq_ok h with ⟨base1, hseal, h⟩
        rcases bind_eq_ok h with ⟨shared, hshare, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        rcases Leap.Refinement.Terms.arc_exclusive_mut_eq hmut with ⟨rfl, hback⟩
        have hbBase : SessionBaseBackingWF a1.base :=
          (sessionArenaBackingWF_iff_base a1).mp hb1
        rcases storage_base_seal_spec hbBase hseal with ⟨hs1, hlenSeal, _, _⟩
        rcases storage_base_share_sealed_wf hs1 hshare with ⟨hsShared, hlenShare, _⟩
        have hbase1_len : a1.base.len.val = sessionArenaLen a := by
          have h1 := hlen1
          unfold sessionArenaLen at h1
          simp only [alloc.sync.Arc.deref, htail1, List.length_nil, Nat.add_zero] at h1
          exact h1
        have hback_eq : (back base1).deref = base1 := by
          simp [alloc.sync.Arc.deref, hback base1]
        have hb' : SessionArenaBackingWF { a1 with base := back base1 } := by
          rw [sessionArenaBackingWF_iff_base]
          simpa [hback_eq] using sessionBaseSealedWF_to_backing hs1
        have hlen' : sessionArenaLen { a1 with base := back base1 } = sessionArenaLen a := by
          unfold sessionArenaLen
          simp only [hback_eq, htail1, List.length_nil, Nat.add_zero, hlenSeal]
          exact hbase1_len
        refine ⟨hb', hlen', (fun hn => nomatch hn), ?_⟩
        intro sh hsh
        cases Option.some.inj hsh
        refine ⟨by simpa [hback_eq] using hs1, htail1, ?_, by rw [hpriv1, hPrivF],
          by rw [hleases1, hLeases0], hsShared, ?_, ?_⟩
        · simpa [hback_eq, hlenSeal] using hbase1_len
        · simpa [hback_eq] using hlenShare
        · rw [hlenShare, hlenSeal, hbase1_len]

/-! ## `env.Environment.freeze_tables` -/

/-- `env.Environment.freeze_tables` preserves `SessionArenaBackingWF`, `sessionArenaLen` on both
parent name arenas, and all non-arena environment fields across every normal return — including
`o = none` after partial mutation where `names` was frozen/sealed and `name_keys` then returned
`none`. On every `o = none` return, `e'.name_keys = e.name_keys` holds unconditionally (even when
`e'.names` was sealed). On `o = some (namesBase, nameKeysBase, nm, ni, decls)`, both returned
bases satisfy `SessionBaseSealedWF` with `.len.val` equal to the corresponding parent
`sessionArenaLen`. -/
theorem env_freeze_tables_arena_backing_wf (w64 : System.Platform.numBits = 64)
    {e e' : Kernel.env.Environment}
    {o : Option (Kernel.storage.Base (alloc.sync.Arc Str) ×
      Kernel.storage.Base Kernel.env.NameKey ×
      Kernel.storage.Map (alloc.sync.Arc Str) Std.U32 ×
      Kernel.storage.Map Kernel.env.NameKey Std.U32 ×
      Kernel.storage.Map Std.U32 (alloc.sync.Arc Kernel.env.Decl))}
    (hlenN : sessionArenaLen e.names < 2 ^ 64)
    (hlenK : sessionArenaLen e.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF e.names)
    (hbK : SessionArenaBackingWF e.name_keys)
    (h : Kernel.env.Environment.freeze_tables e = .ok (o, e')) :
    SessionArenaBackingWF e'.names ∧
    SessionArenaBackingWF e'.name_keys ∧
    sessionArenaLen e'.names = sessionArenaLen e.names ∧
    sessionArenaLen e'.name_keys = sessionArenaLen e.name_keys ∧
    e.compact_name_intern = none ∧
    e' = { e with names := e'.names, name_keys := e'.name_keys } ∧
    (o = none → e'.name_keys = e.name_keys) ∧
    (∀ namesBase nameKeysBase nm ni decls,
      o = some (namesBase, nameKeysBase, nm, ni, decls) →
      SessionBaseSealedWF e'.names.base.deref ∧
      e'.names.tail.val = [] ∧
      SessionBaseSealedWF e'.name_keys.base.deref ∧
      e'.name_keys.tail.val = [] ∧
      SessionBaseSealedWF namesBase ∧
      SessionBaseSealedWF nameKeysBase ∧
      namesBase.len = e'.names.base.deref.len ∧
      nameKeysBase.len = e'.name_keys.base.deref.len ∧
      namesBase.len.val = sessionArenaLen e.names ∧
      nameKeysBase.len.val = sessionArenaLen e.name_keys) := by
  unfold Kernel.env.Environment.freeze_tables at h
  rcases bind_eq_ok h with ⟨_, hma, h⟩
  have hcomp : e.compact_name_intern = none := by
    have htrue := massert_eq_ok_sfb hma
    cases hc : e.compact_name_intern with
    | none => rfl
    | some _ => simp [core.option.Option.is_none, hc] at htrue
  rcases bind_eq_ok h with ⟨b1, _, h⟩
  rcases if_eq_ok_sfb h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨hbN, hbK, rfl, rfl, hcomp, rfl, fun _ => rfl, fun _ _ _ _ _ hs => by cases hs⟩
  · rcases bind_eq_ok h with ⟨b2, _, h⟩
    rcases if_eq_ok_sfb h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨hbN, hbK, rfl, rfl, hcomp, rfl, fun _ => rfl, fun _ _ _ _ _ hs => by cases hs⟩
    · rcases bind_eq_ok h with ⟨⟨oN, aN⟩, hsealN, h⟩
      rcases verified_arena_seal_shared_backing_wf w64 hlenN hbN hsealN with
        ⟨hbN', hlenN', hnoneN, hsomeN⟩
      cases oN with
      | none =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨hbN', hbK, hlenN', rfl, hcomp, rfl, fun _ => rfl, fun _ _ _ _ _ hs => by cases hs⟩
      | some namesBase =>
        rcases hsomeN namesBase rfl with
          ⟨hsParentN, htailN, _, _, _, hsBaseN, hlenBaseN_eq, hlenBaseN_val⟩
        rcases bind_eq_ok h with ⟨⟨oK, aK⟩, hsealK, h⟩
        rcases verified_arena_seal_shared_backing_wf w64 hlenK hbK hsealK with
          ⟨hbK', hlenK', hnoneK, hsomeK⟩
        cases oK with
        | none =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          exact ⟨hbN', hbK', hlenN', hlenK', hcomp, rfl, fun _ => hnoneK rfl,
            fun _ _ _ _ _ hs => by cases hs⟩
        | some nameKeysBase =>
          rcases hsomeK nameKeysBase rfl with
            ⟨hsParentK, htailK, _, _, _, hsBaseK, hlenBaseK_eq, hlenBaseK_val⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          refine ⟨hbN', hbK', hlenN', hlenK', hcomp, rfl, (fun hn => nomatch hn), ?_⟩
          intro nb nkb nm ni decls hsome
          rcases Prod.mk.inj (Option.some.inj hsome) with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, _⟩
          exact ⟨hsParentN, htailN, hsParentK, htailK, hsBaseN, hsBaseK,
            hlenBaseN_eq, hlenBaseK_eq, hlenBaseN_val, hlenBaseK_val⟩

/-- Specialization of `env_freeze_tables_arena_backing_wf` on `o = none`: preserves
`SessionArenaBackingWF` and `sessionArenaLen` on both parent name arenas, keeps all non-arena
fields unchanged, and guarantees `e'.name_keys = e.name_keys` even on the partial-mutation path
where `e'.names` was already frozen and sealed. -/
theorem env_freeze_tables_none_arena_backing_wf (w64 : System.Platform.numBits = 64)
    {e e' : Kernel.env.Environment}
    (hlenN : sessionArenaLen e.names < 2 ^ 64)
    (hlenK : sessionArenaLen e.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF e.names)
    (hbK : SessionArenaBackingWF e.name_keys)
    (h : Kernel.env.Environment.freeze_tables e = .ok (none, e')) :
    SessionArenaBackingWF e'.names ∧
    SessionArenaBackingWF e'.name_keys ∧
    sessionArenaLen e'.names = sessionArenaLen e.names ∧
    sessionArenaLen e'.name_keys = sessionArenaLen e.name_keys ∧
    e' = { e with names := e'.names, name_keys := e'.name_keys } ∧
    e'.name_keys = e.name_keys := by
  rcases env_freeze_tables_arena_backing_wf w64 hlenN hlenK hbN hbK h with
    ⟨hbN', hbK', hlenN', hlenK', _, hrec, hnone, _⟩
  exact ⟨hbN', hbK', hlenN', hlenK', hrec, hnone rfl⟩

/-- Specialization of `env_freeze_tables_arena_backing_wf` on `o = some ...`, deriving equal
base lengths `nameKeysBase.len = namesBase.len` whenever the parent arenas had equal length. -/
theorem env_freeze_tables_some_bases_wf (w64 : System.Platform.numBits = 64)
    {e e' : Kernel.env.Environment}
    {namesBase : Kernel.storage.Base (alloc.sync.Arc Str)}
    {nameKeysBase : Kernel.storage.Base Kernel.env.NameKey}
    {nm : Kernel.storage.Map (alloc.sync.Arc Str) Std.U32}
    {ni : Kernel.storage.Map Kernel.env.NameKey Std.U32}
    {decls : Kernel.storage.Map Std.U32 (alloc.sync.Arc Kernel.env.Decl)}
    (hlenN : sessionArenaLen e.names < 2 ^ 64)
    (hlenK : sessionArenaLen e.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF e.names)
    (hbK : SessionArenaBackingWF e.name_keys)
    (heqLen : sessionArenaLen e.name_keys = sessionArenaLen e.names)
    (h : Kernel.env.Environment.freeze_tables e =
      .ok (some (namesBase, nameKeysBase, nm, ni, decls), e')) :
    SessionBaseSealedWF namesBase ∧
    SessionBaseSealedWF nameKeysBase ∧
    namesBase.len.val = sessionArenaLen e.names ∧
    nameKeysBase.len.val = sessionArenaLen e.name_keys ∧
    nameKeysBase.len = namesBase.len := by
  rcases env_freeze_tables_arena_backing_wf w64 hlenN hlenK hbN hbK h with
    ⟨_, _, _, _, _, _, _, hsome⟩
  rcases hsome namesBase nameKeysBase nm ni decls rfl with
    ⟨_, _, _, _, hsN, hsK, _, _, hlenN', hlenK'⟩
  have hlenEq : nameKeysBase.len = namesBase.len :=
    usize_eq_of_val_eq_sfb (by rw [hlenK', hlenN', heqLen])
  exact ⟨hsN, hsK, hlenN', hlenK', hlenEq⟩

end LeapRefinement.Reader
