module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionLifecycle
public import LeapRefinement.Reader.SessionCopies
public import LeapRefinement.Reader.SessionFinishRead

/-!
# Nested-Checkpoint Frame Supply for `env.name_intern`

Instantiates the generic `{K, V}` `Kernel.storage.Map` nested-checkpoint frame algebra from
`LeapRefinement.Reader.SessionCopies` for `env.name_intern` and supplies
`SessionMapRollbackBounded self.env.name_intern cp.names.val` from saved frames across
initialization, ordinary and compact interner writes, record ingestion, reserve/rehash,
compact activation, `begin_read`, one-shot release, page trimming, view transitions, and
nested transactions.

1. **Predicate and generic helpers**:
   - `SessionNameInternFrames`: `SessionMapPredFrames (fun d b => d.val < b)` on
     `env.name_intern`.
   - `option_compact_name_intern_wf_of_none`: discharges `OptionCompactNameInternWF none b`.
   - `storage_map_reserve_pred_inv`: linked-model normal-return identity `m' = m` for
     `storage.Map.reserve` (generic in `{K, V}`).
   - `storage_map_insert_u32_frames`: frame-only `storage.Map.insert` preservation for any key
     type `K` and `V = Std.U32` via constant bound `2 ^ 32`, requiring no live arena bound.
2. **Initialization, ordinary/compact writes, and record ingestion**:
   - `Environment.new`, `parse.Input.new`, `parse.Input.new_root`.
   - `Environment.intern_name_in`, `str_name_in`, `str_name`, `num_name_in`, `num_name`,
     `name`, `replace_prefix`, and `append_after`.
   - `parse.Input.name_record`, `level_record`, and `expr_record`.
3. **Reserve, compact activation, `begin_read`, release, `trim_pass`, and views**:
   - `Environment.enable_compact_name_intern`, `reserve_for_export`, `parse.Input.begin_read`
     (sufficient guard for arbitrary frames plus unconditional empty-undo arm),
     `drop_intern_for_checking`, `release_ingest_tables`, `trim_pass`, and the three view
     transitions (`restore_partial_definitions`, `enter_module_view`, `enter_root_view`).
4. **Flush and transaction suppliers**:
   - `parse.Input.flush` (specializing `SessionFinishRead.parse_input_flush_with_order_views_len`
     to `false`).
   - `Environment.{begin,commit,rollback}_transaction`, `Input.checkpoint_after_flush`,
     `Input.checkpoint`, `Input.commit_checkpoint`, and `Input.rollback` (replacing `hni` alone,
     and replacing both `hni` and `hcop` together), preserving outer frames and keeping `hcni`
     and `him` explicit (checkpoint-token pairing remains an external driver obligation).
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Section 1: Predicate and Generic Helpers -/

/-- Nested-checkpoint undo-frame invariant on `env.name_intern` (outermost-to-innermost
saved arena-length bounds). -/
def SessionNameInternFrames
    (m : Kernel.storage.Map Kernel.env.NameKey Std.U32) (bounds : List Nat) : Prop :=
  SessionMapPredFrames (fun d b => d.val < b) m bounds

private theorem if_eq_ok_ni {P : Prop} [Decidable P] {α : Type _} {a b : Result α} {r : α}
    (h : (if P then a else b) = .ok r) :
    (P ∧ a = .ok r) ∨ (¬ P ∧ b = .ok r) := by
  by_cases hp : P
  · left; simp only [ite_eq_left hp] at h; exact ⟨hp, h⟩
  · right; simp only [ite_eq_right hp] at h; exact ⟨hp, h⟩

private theorem option_as_mut_ni {T : Type _} {o o1 : Option T}
    {back : Option T → Option T}
    (h : core.option.Option.as_mut o = .ok (o1, back)) :
    o1 = o ∧ (o = none → back none = none) ∧ (∀ x y, o = some x → back (some y) = some y) := by
  unfold core.option.Option.as_mut at h
  cases o with
  | none =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ => rfl, fun _ _ hnone => (by cases hnone)⟩
  | some x =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, fun hnone => (by cases hnone), fun _ _ _ => rfl⟩

/-- `OptionCompactNameInternWF` holds trivially when `compact_name_intern = none`. -/
theorem option_compact_name_intern_wf_of_none
    {c : Option Kernel.env.CompactNameIntern} {b : Nat}
    (h : c = none) :
    OptionCompactNameInternWF c b := by
  subst h
  trivial

/-- On normal return in the linked model, `storage.Map.reserve` returns the map unchanged,
preserving `SessionMapPredBounded` and `SessionMapPredFrames` for any predicate and bounds. -/
theorem storage_map_reserve_pred_inv {K V : Type}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {SH : Kernel.storage.StableHash K}
    {m m' : Kernel.storage.Map K V} {additional : Std.Usize}
    (h : Kernel.storage.Map.reserve H E SH m additional = .ok m') :
    m' = m := by
  unfold Kernel.storage.Map.reserve at h
  rcases bind_eq_ok h with ⟨hm, hres, h⟩
  unfold std.collections.hash.map.HashMap.reserve at hres
  rcases bind_eq_ok hres with ⟨sz, _, hres⟩
  rcases if_eq_ok_ni hres with ⟨_, hres⟩ | ⟨_, hres⟩
  · cases Result.ok_injective hres
    cases Result.ok_injective h
    rfl
  · simp at hres

/-- Generic `{K}` `V = Std.U32` frame-only `storage.Map.insert` preservation via constant
bound `2 ^ 32`, requiring no live arena bound on `m` or `val`. -/
theorem storage_map_insert_u32_frames {K : Type}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {SH : Kernel.storage.StableHash K}
    {C : core.clone.Clone K} {PR : Kernel.storage.PageRecord (K × Std.U32)}
    (hE : LawfulEqK E) (hC : CloneIdK C)
    {m m' : Kernel.storage.Map K Std.U32} {k : K} {val : Std.U32} {bounds : List Nat}
    (hf : SessionMapPredFrames (fun (d : Std.U32) b => d.val < b) m bounds)
    (h : Kernel.storage.Map.insert H E SH C PR m k val = .ok m') :
    SessionMapPredFrames (fun (d : Std.U32) b => d.val < b) m' bounds := by
  have hb : SessionMapPredBounded (fun (d : Std.U32) b => d.val < b) m (2 ^ 32) :=
    ⟨hf.1, fun p _ => p.2.bv.isLt⟩
  have hval : val.val < 2 ^ 32 := val.bv.isLt
  exact (storage_map_insert_pred_inv (P := fun (d : Std.U32) b => d.val < b)
    hE hC hb hf hval h).2

/-! ## Section 2: Initialization, Ordinary/Compact Writes, and Record Ingestion -/

private theorem name_map_mut_fields_ni
    {e : Kernel.env.Environment}
    {m : Kernel.storage.Map (alloc.sync.Arc Str) Std.U32}
    {back : Kernel.storage.Map (alloc.sync.Arc Str) Std.U32 → Kernel.env.Environment}
    (h : Kernel.env.Environment.name_map_mut e = .ok (m, back)) :
    ∀ m1, (back m1).name_intern = e.name_intern ∧
      (back m1).compact_name_intern = e.compact_name_intern := by
  unfold Kernel.env.Environment.name_map_mut at h
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
  intro m1
  exact ⟨rfl, rfl⟩

private theorem decls_mut_fields_ni
    {e : Kernel.env.Environment}
    {m : Kernel.storage.Map Std.U32 (alloc.sync.Arc Kernel.env.Decl)}
    {back : Kernel.storage.Map Std.U32 (alloc.sync.Arc Kernel.env.Decl) → Kernel.env.Environment}
    (h : Kernel.env.Environment.decls_mut e = .ok (m, back)) :
    ∀ m1, (back m1).name_intern = e.name_intern ∧
      (back m1).compact_name_intern = e.compact_name_intern := by
  unfold Kernel.env.Environment.decls_mut at h
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
  intro m1
  exact ⟨rfl, rfl⟩

private theorem record_new_name_fields_ni
    {e e' : Kernel.env.Environment} {n found : Std.U32} {key : Kernel.env.NameKey}
    {display : alloc.sync.Arc Str} {track : Bool}
    (h : Kernel.env.Environment.record_new_name e n key display track = .ok (found, e')) :
    e'.name_intern = e.name_intern ∧ e'.compact_name_intern = e.compact_name_intern := by
  unfold Kernel.env.Environment.record_new_name at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  cases s with
  | inr p =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    rcases if_eq_ok_ni hs with ⟨_, hs⟩ | ⟨_, hs⟩
    · cases Result.ok_injective hs
    · rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨b, _, hs⟩
      rcases if_eq_ok_ni hs with ⟨_, hs⟩ | ⟨_, hs⟩
      · cases Result.ok_injective hs
      · rcases bind_eq_ok hs with ⟨_, _, hs⟩
        cases Sum.inr.inj (Result.ok_injective hs)
        exact ⟨rfl, rfl⟩
  | inl _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨b, _, h⟩
    rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨b1, _, h⟩
      rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨rfl, rfl⟩
      · rcases bind_eq_ok h with ⟨⟨_, back⟩, hmut, h⟩
        rcases bind_eq_ok h with ⟨m2, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact name_map_mut_fields_ni hmut m2
    · rcases bind_eq_ok h with ⟨⟨o, _⟩, _, h⟩
      cases o with
      | none =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨b1, _, h⟩
        rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨rfl, rfl⟩
        · rcases bind_eq_ok h with ⟨⟨_, back⟩, hmut, h⟩
          rcases bind_eq_ok h with ⟨m2, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact name_map_mut_fields_ni hmut m2
      | some _ =>
        rcases bind_eq_ok h with ⟨⟨b1, _⟩, _, h⟩
        rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨rfl, rfl⟩
        · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨rfl, rfl⟩

/-- `env.Environment.new` establishes `SessionNameInternFrames e.name_intern []` and
`e.compact_name_intern = none`. -/
theorem env_new_name_intern_frames
    {e : Kernel.env.Environment}
    (h : Kernel.env.Environment.new = .ok e) :
    SessionNameInternFrames e.name_intern [] ∧ e.compact_name_intern = none := by
  unfold Kernel.env.Environment.new at h
  rcases bind_eq_ok h with ⟨e0, hdef, h⟩
  have he0 : SessionNameInternFrames e0.name_intern [] ∧ e0.compact_name_intern = none := by
    unfold Kernel.env.Environment.Insts.CoreDefaultDefault.default at hdef
    rcases bind_eq_ok hdef with ⟨_, _, hdef⟩
    rcases bind_eq_ok hdef with ⟨_, _, hdef⟩
    rcases bind_eq_ok hdef with ⟨_, _, hdef⟩
    rcases bind_eq_ok hdef with ⟨_, _, hdef⟩
    rcases bind_eq_ok hdef with ⟨m0, hm0, hdef⟩
    rcases bind_eq_ok hdef with ⟨o0, ho0, hdef⟩
    rcases bind_eq_ok hdef with ⟨_, _, hdef⟩
    rcases bind_eq_ok hdef with ⟨_, _, hdef⟩
    rcases bind_eq_ok hdef with ⟨_, _, hdef⟩
    rcases bind_eq_ok hdef with ⟨_, _, hdef⟩
    cases Result.ok_injective hdef
    have hmf : SessionNameInternFrames m0 [] :=
      (storage_map_default_pred_inv (P := fun (d : Std.U32) b => d.val < b) (b := 0) hm0).2
    have hon : o0 = none := by
      unfold core.option.Option.Insts.CoreDefaultDefault.default at ho0
      exact (Result.ok_injective ho0).symm
    exact ⟨hmf, hon⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨m, hins, h⟩
  rcases bind_eq_ok h with ⟨⟨_, back⟩, hmut, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨m2, _, h⟩
  cases Result.ok_injective h
  have hmf : SessionNameInternFrames m [] :=
    storage_map_insert_u32_frames lawfulEq_nameKey cloneId_nameKey he0.1 hins
  rcases name_map_mut_fields_ni hmut m2 with ⟨hni, hcni⟩
  exact ⟨by rw [hni]; exact hmf, by rw [hcni]; exact he0.2⟩

/-- `parse.Input.new` establishes `SessionNameInternFrames s0.env.name_intern []` and
`s0.env.compact_name_intern = none`. -/
theorem parse_input_new_name_intern_frames
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {s0 : Kernel.parse.Input}
    (h : Kernel.parse.Input.new threads = .ok s0) :
    SessionNameInternFrames s0.env.name_intern [] ∧ s0.env.compact_name_intern = none := by
  unfold Kernel.parse.Input.new at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨e, he, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  exact env_new_name_intern_frames he

/-- `parse.Input.new_root` establishes `SessionNameInternFrames s0.env.name_intern []` and
`s0.env.compact_name_intern = none`. -/
theorem parse_input_new_root_name_intern_frames
    {threads : core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner}
    {s0 : Kernel.parse.Input}
    (h : Kernel.parse.Input.new_root threads = .ok s0) :
    SessionNameInternFrames s0.env.name_intern [] ∧ s0.env.compact_name_intern = none := by
  unfold Kernel.parse.Input.new_root at h
  rcases bind_eq_ok h with ⟨s1, hs1, h⟩
  unfold Kernel.parse.Input.into_root at h
  rcases Result.ok_injective h with rfl
  have h1 := parse_input_new_name_intern_frames hs1
  exact h1

/-- `env.Environment.intern_name_in` preserves `SessionNameInternFrames` for any `bounds`
and leaves `compact_name_intern` unchanged, needing no arena or live-bound premise. -/
theorem env_intern_name_in_name_intern_frames
    {env env' : Kernel.env.Environment} {key : Kernel.env.NameKey}
    {buf buf' : String} {track : Bool} {n : Std.U32} {bounds : List Nat}
    (hf : SessionNameInternFrames env.name_intern bounds)
    (h : Kernel.env.Environment.intern_name_in env key buf track = .ok (n, env', buf')) :
    SessionNameInternFrames env'.name_intern bounds ∧
    env'.compact_name_intern = env.compact_name_intern := by
  unfold Kernel.env.Environment.intern_name_in at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨n0, _, h⟩
  rcases bind_eq_ok h with ⟨⟨ent, entry_back⟩, hent, h⟩
  have hflat : env.name_intern.flat = none := hf.1
  unfold Kernel.storage.Map.entry at hent
  rw [hflat] at hent
  rcases if_eq_ok_ni hent with ⟨_, hent⟩ | ⟨hfalse, _⟩
  swap
  · exact (hfalse rfl).elim
  cases hundo : env.name_intern.undo with
  | none =>
    have hbnil : bounds = [] := by
      have hm := hf.2
      rw [hundo] at hm
      exact hm
    rw [hundo] at hent
    rcases if_eq_ok_ni hent with ⟨_, hent⟩ | ⟨hfalse, _⟩
    swap
    · exact (hfalse rfl).elim
    unfold Kernel.storage.Map.local_entry at hent
    rcases bind_eq_ok hent with ⟨⟨he0, eback0⟩, _, hent⟩
    cases he0 with
    | Occupied oe =>
      rcases bind_eq_ok hent with ⟨_, _, hent⟩
      rcases bind_eq_ok hent with ⟨_, _, hent⟩
      rcases Prod.mk.inj (Result.ok_injective hent) with ⟨rfl, rfl⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, -⟩
      refine ⟨⟨hflat, ?_⟩, rfl⟩
      rw [hundo, hbnil]
    | Vacant ve =>
      rcases Prod.mk.inj (Result.ok_injective hent) with ⟨rfl, rfl⟩
      rcases bind_eq_ok h with ⟨⟨⟨key1, ent1⟩, wback⟩, _, h⟩
      rcases bind_eq_ok h with ⟨s, hs, h⟩
      cases s with
      | inr t =>
        rcases Result.ok_injective h with rfl
        cases key1 with
        | Root =>
          cases Sum.inr.inj (Result.ok_injective hs)
          refine ⟨⟨hflat, ?_⟩, rfl⟩
          rw [hundo, hbnil]
        | Str _ _ =>
          rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩
          cases Result.ok_injective hs
        | Num _ _ =>
          rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩
          cases Result.ok_injective hs
      | inl t =>
        rcases t with ⟨buf1, key2, display⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨ent2, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, self1⟩, hrec, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, -⟩
        rcases record_new_name_fields_ni hrec with ⟨hni, hcni⟩
        refine ⟨?_, hcni⟩
        rw [hni]
        refine ⟨hflat, ?_⟩
        rw [hundo, hbnil]
  | some u0 =>
    rw [hundo] at hent
    rcases if_eq_ok_ni hent with ⟨hfalse, _⟩ | ⟨_, hent⟩
    · cases hfalse
    unfold Kernel.storage.Map.overlay_entry at hent
    rcases bind_eq_ok hent with ⟨o, _, hent⟩
    cases o with
    | some value =>
      rcases bind_eq_ok hent with ⟨_, _, hent⟩
      rcases Prod.mk.inj (Result.ok_injective hent) with ⟨rfl, rfl⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, -⟩
      exact ⟨hf, rfl⟩
    | none =>
      rcases Prod.mk.inj (Result.ok_injective hent) with ⟨rfl, rfl⟩
      rcases bind_eq_ok h with ⟨⟨⟨key1, ent1⟩, wback⟩, hwk, h⟩
      unfold Kernel.storage.VacantEntry.with_key at hwk
      rcases bind_eq_ok hwk with ⟨_, _, hwk⟩
      rcases Prod.mk.inj (Result.ok_injective hwk) with ⟨hpair, rfl⟩
      rcases Prod.mk.inj hpair with ⟨-, rfl⟩
      rcases bind_eq_ok h with ⟨s, hs, h⟩
      cases s with
      | inr t =>
        rcases Result.ok_injective h with rfl
        cases key1 with
        | Root =>
          cases Sum.inr.inj (Result.ok_injective hs)
          exact ⟨hf, rfl⟩
        | Str _ _ =>
          rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩
          cases Result.ok_injective hs
        | Num _ _ =>
          rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩
          cases Result.ok_injective hs
      | inl t =>
        rcases t with ⟨buf1, key2, display⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨ent2, hvins, h⟩
        unfold Kernel.storage.VacantEntry.insert at hvins
        rcases bind_eq_ok hvins with ⟨m1, hins, hvins⟩
        cases Result.ok_injective hvins
        rcases bind_eq_ok h with ⟨⟨_, self1⟩, hrec, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, -⟩
        rcases record_new_name_fields_ni hrec with ⟨hni, hcni⟩
        have hmf : SessionNameInternFrames m1 bounds :=
          storage_map_insert_u32_frames lawfulEq_nameKey cloneId_nameKey hf hins
        exact ⟨by rw [hni]; exact hmf, hcni⟩

private theorem str_name_in_loop_fields_ni
    (part : Str)
    (as_mut_back : Option Kernel.env.CompactNameIntern → Option Kernel.env.CompactNameIntern)
    (hback : ∀ y, as_mut_back (some y) = some y) :
    ∀ (a : alloc.sync.Arc (Kernel.storage.Map Std.U32 (alloc.sync.Arc Kernel.env.Decl)))
      (a1 : Kernel.verified_arena.Arena (alloc.sync.Arc Str))
      (a2 : alloc.sync.Arc (Kernel.storage.Map (alloc.sync.Arc Str) Std.U32))
      (a3 : Kernel.verified_arena.Arena Kernel.env.NameKey)
      (m : Kernel.storage.Map Kernel.env.NameKey Std.U32)
      (o : Option (alloc.sync.Arc Kernel.env.CheckingCache))
      (ml ml1 : Kernel.env.MapLedger)
      (i : Std.U64) (i1 : Std.Usize) (o1 : Option (alloc.vec.Vec Std.U32))
      (pre : Std.U32) (buf : String) (track : Bool)
      (cni : Kernel.env.CompactNameIntern) (h0 : Std.U32) (mask i2 : Std.Usize)
      (tail : Slice Kernel.env.NameKey)
      (n : Std.U32) (env' : Kernel.env.Environment) (buf' : String),
      Kernel.env.Environment.str_name_in_loop part as_mut_back a a1 a2 a3 m o ml ml1 i i1 o1
        pre buf track cni h0 mask i2 tail = .ok (n, env', buf') →
      env'.name_intern = m ∧ env'.compact_name_intern.isSome := by
  partial_induct Kernel.env.Environment.str_name_in_loop
  intro loop ih a a1 a2 a3 m o ml ml1 i i1 o1 pre buf track cni h0 mask i2 tail n env' buf' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨sh, np1⟩, _, h⟩
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  cases s with
  | inr t =>
    rcases if_eq_ok_ni hs with ⟨_, hs⟩ | ⟨_, hs⟩
    · rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩
      rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩
      cases Result.ok_injective hs
    · rcases bind_eq_ok hs with ⟨s1, _, hs⟩
      cases s1 with
      | inr _ => cases Result.ok_injective hs
      | inl _ =>
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        rcases bind_eq_ok hs with ⟨i4, _, hs⟩
        cases Sum.inr.inj (Result.ok_injective hs)
        exact ih a a1 a2 a3 m o ml ml1 i i1 o1 pre buf track cni h0 mask i4 tail n env' buf' h
  | inl t =>
    cases Result.ok_injective h
    rcases if_eq_ok_ni hs with ⟨_, hs⟩ | ⟨_, hs⟩
    · rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨compact, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩
      rcases bind_eq_ok hs with ⟨⟨_, self⟩, hrec, hs⟩
      cases Sum.inl.inj (Result.ok_injective hs)
      rcases record_new_name_fields_ni hrec with ⟨hni, hcni⟩
      exact ⟨hni, by rw [hcni, hback compact]; rfl⟩
    · rcases bind_eq_ok hs with ⟨s1, hs1, hs⟩
      cases s1 with
      | inl _ =>
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        cases Result.ok_injective hs
      | inr t1 =>
        cases Sum.inl.inj (Result.ok_injective hs)
        rcases if_eq_ok_ni hs1 with ⟨_, hs1⟩ | ⟨_, hs1⟩
        · rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
          rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
          rcases bind_eq_ok hs1 with ⟨k, _, hs1⟩
          rcases bind_eq_ok hs1 with ⟨s2, hs2, hs1⟩
          cases s2 with
          | inl _ => cases Result.ok_injective hs1
          | inr t2 =>
            cases Sum.inr.inj (Result.ok_injective hs1)
            cases k with
            | Root => cases Result.ok_injective hs2
            | Num _ _ => cases Result.ok_injective hs2
            | Str kpre kstr =>
              rcases bind_eq_ok hs2 with ⟨s3, hs3, hs2⟩
              cases s3 with
              | inl _ => cases Result.ok_injective hs2
              | inr t3 =>
                cases Sum.inr.inj (Result.ok_injective hs2)
                rcases if_eq_ok_ni hs3 with ⟨_, hs3⟩ | ⟨_, hs3⟩
                · rcases bind_eq_ok hs3 with ⟨_, _, hs3⟩
                  rcases bind_eq_ok hs3 with ⟨b, _, hs3⟩
                  rcases if_eq_ok_ni hs3 with ⟨_, hs3⟩ | ⟨_, hs3⟩
                  · rcases bind_eq_ok hs3 with ⟨_, _, hs3⟩
                    cases Sum.inr.inj (Result.ok_injective hs3)
                    exact ⟨rfl, by rw [hback cni]; rfl⟩
                  · cases Result.ok_injective hs3
                · cases Result.ok_injective hs3
        · cases Result.ok_injective hs1

/-- `env.Environment.str_name_in` preserves `SessionNameInternFrames` in both ordinary and
compact modes, preserves `compact_name_intern = none`, and leaves `name_intern` unchanged in
compact mode. -/
theorem env_str_name_in_name_intern_frames
    {env env' : Kernel.env.Environment} {pre n : Std.U32} {part : Str}
    {buf buf' : String} {track : Bool} {bounds : List Nat}
    (hf : SessionNameInternFrames env.name_intern bounds)
    (h : Kernel.env.Environment.str_name_in env pre part buf track = .ok (n, env', buf')) :
    SessionNameInternFrames env'.name_intern bounds ∧
    (env.compact_name_intern = none → env'.compact_name_intern = none) ∧
    (env.compact_name_intern.isSome →
      env'.name_intern = env.name_intern ∧ env'.compact_name_intern.isSome) := by
  unfold Kernel.env.Environment.str_name_in at h
  rcases bind_eq_ok h with ⟨⟨o, back⟩, hasm, h⟩
  rcases option_as_mut_ni hasm with ⟨rfl, hnone, hsome⟩
  cases hc : env.compact_name_intern with
  | none =>
    rw [hc] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    have hf0 : SessionNameInternFrames
        ({ env with compact_name_intern := back none } : Kernel.env.Environment).name_intern
        bounds := hf
    rcases env_intern_name_in_name_intern_frames hf0 h with ⟨hf', hc'⟩
    exact ⟨hf', fun _ => by rw [hc']; exact hnone hc, fun hs => by cases hs⟩
  | some compact =>
    rw [hc] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases str_name_in_loop_fields_ni part back (fun y => hsome compact y hc) _ _ _ _
        env.name_intern _ _ _ _ _ _ _ _ _ compact _ _ _ _ n env' buf' h with ⟨hni, hs'⟩
    exact ⟨by rw [hni]; exact hf, fun hn => (by cases hn), fun _ => ⟨hni, hs'⟩⟩

/-- `env.Environment.str_name` preserves `SessionNameInternFrames` in both modes. -/
theorem env_str_name_name_intern_frames
    {env env' : Kernel.env.Environment} {pre n : Std.U32} {part : Str} {bounds : List Nat}
    (hf : SessionNameInternFrames env.name_intern bounds)
    (h : Kernel.env.Environment.str_name env pre part = .ok (n, env')) :
    SessionNameInternFrames env'.name_intern bounds ∧
    (env.compact_name_intern = none → env'.compact_name_intern = none) ∧
    (env.compact_name_intern.isSome →
      env'.name_intern = env.name_intern ∧ env'.compact_name_intern.isSome) := by
  unfold Kernel.env.Environment.str_name at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, env1, _⟩, hs, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
  exact env_str_name_in_name_intern_frames hf hs

private theorem num_name_in_loop_fields_ni
    (as_mut_back : Option Kernel.env.CompactNameIntern → Option Kernel.env.CompactNameIntern)
    (hback : ∀ y, as_mut_back (some y) = some y) :
    ∀ (a : alloc.sync.Arc (Kernel.storage.Map Std.U32 (alloc.sync.Arc Kernel.env.Decl)))
      (a1 : Kernel.verified_arena.Arena (alloc.sync.Arc Str))
      (a2 : alloc.sync.Arc (Kernel.storage.Map (alloc.sync.Arc Str) Std.U32))
      (a3 : Kernel.verified_arena.Arena Kernel.env.NameKey)
      (m : Kernel.storage.Map Kernel.env.NameKey Std.U32)
      (o : Option (alloc.sync.Arc Kernel.env.CheckingCache))
      (ml ml1 : Kernel.env.MapLedger)
      (i : Std.U64) (i1 : Std.Usize) (o1 : Option (alloc.vec.Vec Std.U32))
      (pre : Std.U32) (num : num_bigint.biguint.BigUint) (buf : String) (track : Bool)
      (cni : Kernel.env.CompactNameIntern) (h0 : Std.U32) (mask i2 : Std.Usize)
      (tail : Slice Kernel.env.NameKey)
      (n : Std.U32) (env' : Kernel.env.Environment) (buf' : String),
      Kernel.env.Environment.num_name_in_loop as_mut_back a a1 a2 a3 m o ml ml1 i i1 o1
        pre num buf track cni h0 mask i2 tail = .ok (n, env', buf') →
      env'.name_intern = m ∧ env'.compact_name_intern.isSome := by
  partial_induct Kernel.env.Environment.num_name_in_loop
  intro loop ih a a1 a2 a3 m o ml ml1 i i1 o1 pre num buf track cni h0 mask i2 tail n env' buf' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨sh, np1⟩, _, h⟩
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  cases s with
  | inr t =>
    rcases if_eq_ok_ni hs with ⟨_, hs⟩ | ⟨_, hs⟩
    · rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩
      rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩
      cases Result.ok_injective hs
    · rcases bind_eq_ok hs with ⟨s1, _, hs⟩
      cases s1 with
      | inr _ => cases Result.ok_injective hs
      | inl _ =>
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        rcases bind_eq_ok hs with ⟨i4, _, hs⟩
        cases Sum.inr.inj (Result.ok_injective hs)
        exact ih a a1 a2 a3 m o ml ml1 i i1 o1 pre num buf track cni h0 mask i4 tail n env' buf' h
  | inl t =>
    cases Result.ok_injective h
    rcases if_eq_ok_ni hs with ⟨_, hs⟩ | ⟨_, hs⟩
    · rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨compact, _, hs⟩
      rcases bind_eq_ok hs with ⟨⟨_, _⟩, _, hs⟩
      rcases bind_eq_ok hs with ⟨⟨_, self⟩, hrec, hs⟩
      cases Sum.inl.inj (Result.ok_injective hs)
      rcases record_new_name_fields_ni hrec with ⟨hni, hcni⟩
      exact ⟨hni, by rw [hcni, hback compact]; rfl⟩
    · rcases bind_eq_ok hs with ⟨s1, hs1, hs⟩
      cases s1 with
      | inl _ =>
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        cases Result.ok_injective hs
      | inr t1 =>
        cases Sum.inl.inj (Result.ok_injective hs)
        rcases if_eq_ok_ni hs1 with ⟨_, hs1⟩ | ⟨_, hs1⟩
        · rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
          rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
          rcases bind_eq_ok hs1 with ⟨k, _, hs1⟩
          rcases bind_eq_ok hs1 with ⟨s2, hs2, hs1⟩
          cases s2 with
          | inl _ => cases Result.ok_injective hs1
          | inr t2 =>
            cases Sum.inr.inj (Result.ok_injective hs1)
            cases k with
            | Root => cases Result.ok_injective hs2
            | Str _ _ => cases Result.ok_injective hs2
            | Num kpre knum =>
              rcases bind_eq_ok hs2 with ⟨s3, hs3, hs2⟩
              cases s3 with
              | inl _ => cases Result.ok_injective hs2
              | inr t3 =>
                cases Sum.inr.inj (Result.ok_injective hs2)
                rcases if_eq_ok_ni hs3 with ⟨_, hs3⟩ | ⟨_, hs3⟩
                · rcases bind_eq_ok hs3 with ⟨b, _, hs3⟩
                  rcases if_eq_ok_ni hs3 with ⟨_, hs3⟩ | ⟨_, hs3⟩
                  · rcases bind_eq_ok hs3 with ⟨_, _, hs3⟩
                    cases Sum.inr.inj (Result.ok_injective hs3)
                    exact ⟨rfl, by rw [hback cni]; rfl⟩
                  · cases Result.ok_injective hs3
                · cases Result.ok_injective hs3
        · cases Result.ok_injective hs1

/-- `env.Environment.num_name_in` preserves `SessionNameInternFrames` in both ordinary and
compact modes, preserves `compact_name_intern = none`, and leaves `name_intern` unchanged in
compact mode. -/
theorem env_num_name_in_name_intern_frames
    {env env' : Kernel.env.Environment} {pre n : Std.U32}
    {num : num_bigint.biguint.BigUint} {buf buf' : String} {track : Bool}
    {bounds : List Nat}
    (hf : SessionNameInternFrames env.name_intern bounds)
    (h : Kernel.env.Environment.num_name_in env pre num buf track = .ok (n, env', buf')) :
    SessionNameInternFrames env'.name_intern bounds ∧
    (env.compact_name_intern = none → env'.compact_name_intern = none) ∧
    (env.compact_name_intern.isSome →
      env'.name_intern = env.name_intern ∧ env'.compact_name_intern.isSome) := by
  unfold Kernel.env.Environment.num_name_in at h
  rcases bind_eq_ok h with ⟨⟨o, back⟩, hasm, h⟩
  rcases option_as_mut_ni hasm with ⟨rfl, hnone, hsome⟩
  cases hc : env.compact_name_intern with
  | none =>
    rw [hc] at h
    have hf0 : SessionNameInternFrames
        ({ env with compact_name_intern := back none } : Kernel.env.Environment).name_intern
        bounds := hf
    rcases env_intern_name_in_name_intern_frames hf0 h with ⟨hf', hc'⟩
    exact ⟨hf', fun _ => by rw [hc']; exact hnone hc, fun hs => by cases hs⟩
  | some compact =>
    rw [hc] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases num_name_in_loop_fields_ni back (fun y => hsome compact y hc) _ _ _ _
        env.name_intern _ _ _ _ _ _ _ _ _ _ compact _ _ _ _ n env' buf' h with ⟨hni, hs'⟩
    exact ⟨by rw [hni]; exact hf, fun hn => (by cases hn), fun _ => ⟨hni, hs'⟩⟩

/-- `env.Environment.num_name` preserves `SessionNameInternFrames` in both modes. -/
theorem env_num_name_name_intern_frames
    {env env' : Kernel.env.Environment} {pre n : Std.U32}
    {num : num_bigint.biguint.BigUint} {bounds : List Nat}
    (hf : SessionNameInternFrames env.name_intern bounds)
    (h : Kernel.env.Environment.num_name env pre num = .ok (n, env')) :
    SessionNameInternFrames env'.name_intern bounds ∧
    (env.compact_name_intern = none → env'.compact_name_intern = none) ∧
    (env.compact_name_intern.isSome →
      env'.name_intern = env.name_intern ∧ env'.compact_name_intern.isSome) := by
  unfold Kernel.env.Environment.num_name at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, env1, _⟩, hn, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
  exact env_num_name_in_name_intern_frames hf hn

private theorem env_name_loop_name_intern_frames_ni {bounds : List Nat}
    (s : Str) (bytes : Slice Std.U8) :
    ∀ (env : Kernel.env.Environment) (n : Std.U32) (start i : Std.Usize)
      (out : Std.U32) (env' : Kernel.env.Environment),
      SessionNameInternFrames env.name_intern bounds →
      Kernel.env.Environment.name_loop s env bytes n start i = .ok (out, env') →
      SessionNameInternFrames env'.name_intern bounds ∧
      (env.compact_name_intern = none → env'.compact_name_intern = none) ∧
      (env.compact_name_intern.isSome →
        env'.name_intern = env.name_intern ∧ env'.compact_name_intern.isSome) := by
  partial_induct Kernel.env.Environment.name_loop
  intro loop ih env n start i out env' hf h
  dsimp only at h
  rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨s1, hs1, h⟩
    rcases bind_eq_ok h with ⟨⟨env1, n1, start1⟩, hstep, h⟩
    rcases bind_eq_ok h with ⟨i3, _, h⟩
    have h1 : SessionNameInternFrames env1.name_intern bounds ∧
        (env.compact_name_intern = none → env1.compact_name_intern = none) ∧
        (env.compact_name_intern.isSome →
          env1.name_intern = env.name_intern ∧ env1.compact_name_intern.isSome) := by
      cases s1 with
      | inr t =>
        rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, _⟩
        have ht : t.1 = env := by
          rcases if_eq_ok_ni hs1 with ⟨_, hs1⟩ | ⟨_, hs1⟩
          · cases Result.ok_injective hs1
          · rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
            rcases if_eq_ok_ni hs1 with ⟨_, hs1⟩ | ⟨_, hs1⟩
            · cases Result.ok_injective hs1
            · cases Sum.inr.inj (Result.ok_injective hs1); rfl
        rw [ht]
        exact ⟨hf, fun h0 => h0, fun hs => ⟨rfl, hs⟩⟩
      | inl _ =>
        rcases bind_eq_ok hstep with ⟨⟨env2, _⟩, hseg, hstep⟩
        rcases bind_eq_ok hstep with ⟨_, _, hstep⟩
        rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, _⟩
        rcases if_eq_ok_ni hseg with ⟨_, hseg⟩ | ⟨_, hseg⟩
        · rcases bind_eq_ok hseg with ⟨_, _, hseg⟩
          rcases bind_eq_ok hseg with ⟨⟨_, env3⟩, hstr, hseg⟩
          rcases Prod.mk.inj (Result.ok_injective hseg) with ⟨rfl, -⟩
          exact env_str_name_name_intern_frames hf hstr
        · rcases Prod.mk.inj (Result.ok_injective hseg) with ⟨rfl, -⟩
          exact ⟨hf, fun h0 => h0, fun hs => ⟨rfl, hs⟩⟩
    rcases ih env1 n1 start1 i3 out env' h1.1 h with ⟨hf', hnone', hsome'⟩
    exact ⟨hf', fun hn => hnone' (h1.2.1 hn), fun hs =>
      let ⟨hni1, hs1⟩ := h1.2.2 hs
      let ⟨hni2, hs2⟩ := hsome' hs1
      ⟨hni2.trans hni1, hs2⟩⟩
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hf, fun h0 => h0, fun hs => ⟨rfl, hs⟩⟩

/-- `env.Environment.name` preserves `SessionNameInternFrames` in both modes. -/
theorem env_name_name_intern_frames
    {env env' : Kernel.env.Environment} {s : Str} {n : Std.U32} {bounds : List Nat}
    (hf : SessionNameInternFrames env.name_intern bounds)
    (h : Kernel.env.Environment.name env s = .ok (n, env')) :
    SessionNameInternFrames env'.name_intern bounds ∧
    (env.compact_name_intern = none → env'.compact_name_intern = none) ∧
    (env.compact_name_intern.isSome →
      env'.name_intern = env.name_intern ∧ env'.compact_name_intern.isSome) := by
  unfold Kernel.env.Environment.name at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨o, _, h⟩
  cases o with
  | some _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hf, fun h0 => h0, fun hs => ⟨rfl, hs⟩⟩
  | none =>
    rcases bind_eq_ok h with ⟨bytes, _, h⟩
    exact env_name_loop_name_intern_frames_ni s bytes env 0#u32 0#usize 0#usize n env' hf h

private theorem env_replace_prefix_loop_ni {bounds : List Nat}
    (env : Kernel.env.Environment) (old new : Std.U32) :
    ∀ (n : Std.U32) (res : Option Std.U32) (env' : Kernel.env.Environment),
      SessionNameInternFrames env.name_intern bounds →
      Kernel.env.Environment.replace_prefix env n old new = .ok (res, env') →
      SessionNameInternFrames env'.name_intern bounds ∧
      (env.compact_name_intern = none → env'.compact_name_intern = none) ∧
      (env.compact_name_intern.isSome →
        env'.name_intern = env.name_intern ∧ env'.compact_name_intern.isSome) := by
  partial_induct Kernel.env.Environment.replace_prefix
  intro loop ih n res env' hf h
  dsimp only at h
  rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hf, fun h0 => h0, fun hs => ⟨rfl, hs⟩⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨nk, _, h⟩
    cases nk with
    | Root =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨hf, fun h0 => h0, fun hs => ⟨rfl, hs⟩⟩
    | Str pre s =>
      rcases bind_eq_ok h with ⟨⟨o, env1⟩, hrec, h⟩
      rcases ih pre o env1 hf hrec with ⟨hf1, hnone1, hsome1⟩
      cases o with
      | none =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨hf1, hnone1, hsome1⟩
      | some val =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, env2⟩, hstr, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        rcases env_str_name_name_intern_frames hf1 hstr with ⟨hf2, hnone2, hsome2⟩
        exact ⟨hf2, fun hn => hnone2 (hnone1 hn), fun hs =>
          let ⟨hni1, hs1⟩ := hsome1 hs
          let ⟨hni2, hs2⟩ := hsome2 hs1
          ⟨hni2.trans hni1, hs2⟩⟩
    | Num pre i1 =>
      rcases bind_eq_ok h with ⟨⟨o, env1⟩, hrec, h⟩
      rcases ih pre o env1 hf hrec with ⟨hf1, hnone1, hsome1⟩
      cases o with
      | none =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨hf1, hnone1, hsome1⟩
      | some val =>
        rcases bind_eq_ok h with ⟨⟨_, env2⟩, hnum, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        rcases env_num_name_name_intern_frames hf1 hnum with ⟨hf2, hnone2, hsome2⟩
        exact ⟨hf2, fun hn => hnone2 (hnone1 hn), fun hs =>
          let ⟨hni1, hs1⟩ := hsome1 hs
          let ⟨hni2, hs2⟩ := hsome2 hs1
          ⟨hni2.trans hni1, hs2⟩⟩

/-- `env.Environment.replace_prefix` preserves `SessionNameInternFrames` in both modes. -/
theorem env_replace_prefix_name_intern_frames
    {env env' : Kernel.env.Environment} {n old new : Std.U32}
    {res : Option Std.U32} {bounds : List Nat}
    (hf : SessionNameInternFrames env.name_intern bounds)
    (h : Kernel.env.Environment.replace_prefix env n old new = .ok (res, env')) :
    SessionNameInternFrames env'.name_intern bounds ∧
    (env.compact_name_intern = none → env'.compact_name_intern = none) ∧
    (env.compact_name_intern.isSome →
      env'.name_intern = env.name_intern ∧ env'.compact_name_intern.isSome) :=
  env_replace_prefix_loop_ni env old new n res env' hf h

/-- `env.Environment.append_after` preserves `SessionNameInternFrames` in both modes. -/
theorem env_append_after_name_intern_frames
    {env env' : Kernel.env.Environment} {n out : Std.U32} {suffix : Str} {bounds : List Nat}
    (hf : SessionNameInternFrames env.name_intern bounds)
    (h : Kernel.env.Environment.append_after env n suffix = .ok (out, env')) :
    SessionNameInternFrames env'.name_intern bounds ∧
    (env.compact_name_intern = none → env'.compact_name_intern = none) ∧
    (env.compact_name_intern.isSome →
      env'.name_intern = env.name_intern ∧ env'.compact_name_intern.isSome) := by
  unfold Kernel.env.Environment.append_after at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨nk2, _, h⟩
  rcases bind_eq_ok h with ⟨⟨env1, out1⟩, hstep, h⟩
  have h1 : SessionNameInternFrames env1.name_intern bounds ∧
      (env.compact_name_intern = none → env1.compact_name_intern = none) ∧
      (env.compact_name_intern.isSome →
        env1.name_intern = env.name_intern ∧ env1.compact_name_intern.isSome) := by
    cases nk2 with
    | Str pre s =>
      rcases bind_eq_ok hstep with ⟨_, _, hstep⟩
      rcases bind_eq_ok hstep with ⟨_, _, hstep⟩
      rcases bind_eq_ok hstep with ⟨_, _, hstep⟩
      rcases bind_eq_ok hstep with ⟨_, _, hstep⟩
      rcases bind_eq_ok hstep with ⟨_, _, hstep⟩
      rcases bind_eq_ok hstep with ⟨_, _, hstep⟩
      rcases bind_eq_ok hstep with ⟨_, _, hstep⟩
      rcases bind_eq_ok hstep with ⟨_, _, hstep⟩
      rcases bind_eq_ok hstep with ⟨_, _, hstep⟩
      rcases bind_eq_ok hstep with ⟨⟨_, env2⟩, hstr, hstep⟩
      rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, -⟩
      exact env_str_name_name_intern_frames hf hstr
    | Root =>
      rcases bind_eq_ok hstep with ⟨⟨_, env2⟩, hstr, hstep⟩
      rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, -⟩
      exact env_str_name_name_intern_frames hf hstr
    | Num _ _ =>
      rcases bind_eq_ok hstep with ⟨⟨_, env2⟩, hstr, hstep⟩
      rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, -⟩
      exact env_str_name_name_intern_frames hf hstr
  rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact h1
  · rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact h1
    · rcases bind_eq_ok h with ⟨⟨o, env2⟩, hrep, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      rcases env_replace_prefix_name_intern_frames h1.1 hrep with ⟨hf2, hnone2, hsome2⟩
      exact ⟨hf2, fun hn => hnone2 (h1.2.1 hn), fun hs =>
        let ⟨hni1, hs1⟩ := h1.2.2 hs
        let ⟨hni2, hs2⟩ := hsome2 hs1
        ⟨hni2.trans hni1, hs2⟩⟩

private theorem read_name_part_fields_ni
    {self self' : Kernel.parse.Input} {part : Str}
    (h : Kernel.parse.views.Input.read_name_part self part = .ok self') :
    self'.env = self.env ∧
    self'.views.copies = self.views.copies ∧
    self'.views.copy_of = self.views.copy_of ∧
    self'.views.minted = self.views.minted := by
  unfold Kernel.parse.views.Input.read_name_part at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- `parse.Input.name_record` preserves `SessionNameInternFrames` in both modes, preserves
`compact_name_intern = none`, and leaves `views.{copies, copy_of, minted}` unchanged. -/
theorem parse_input_name_record_name_intern_frames
    {self self' : Kernel.parse.Input} {idx pre : Kernel.ingest.Index}
    {part : Kernel.ingest.NamePart}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds : List Nat}
    (hf : SessionNameInternFrames self.env.name_intern bounds)
    (h : Kernel.parse.Input.name_record self idx pre part = .ok (r, self')) :
    SessionNameInternFrames self'.env.name_intern bounds ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.views.copies = self.views.copies ∧
    self'.views.copy_of = self.views.copy_of ∧
    self'.views.minted = self.views.minted := by
  unfold Kernel.parse.Input.name_record at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hf, fun h0 => h0, rfl, rfl, rfl⟩
  · rcases bind_eq_ok h with ⟨rn, _, h⟩
    cases rn with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨hf, fun h0 => h0, rfl, rfl, rfl⟩
    | Ok val =>
      cases part with
      | Str part1 =>
        rcases bind_eq_ok h with ⟨self1, hrnp, h⟩
        rcases read_name_part_fields_ni hrnp with ⟨he1, hc1, hco1, hm1⟩
        rcases bind_eq_ok h with ⟨⟨_, e⟩, hstr, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        rw [he1] at hstr
        rcases env_str_name_name_intern_frames hf hstr with ⟨hf', hnone', _⟩
        exact ⟨hf', hnone', hc1, hco1, hm1⟩
      | Num num1 =>
        rcases bind_eq_ok h with ⟨⟨_, e⟩, hnum, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        rcases env_num_name_name_intern_frames hf hnum with ⟨hf', hnone', _⟩
        exact ⟨hf', hnone', rfl, rfl, rfl⟩

/-- `parse.Input.level_record` preserves `self'.env = self.env` (reusing
`SessionCore.parse_input_level_record_session_wf`). -/
theorem parse_input_level_record_name_intern_frames
    {self self' : Kernel.parse.Input} {idx : Kernel.ingest.Index}
    {lvl : Kernel.ingest.LevelRecord}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (h : Kernel.parse.Input.level_record self idx lvl = .ok (r, self')) :
    self'.env = self.env :=
  (parse_input_level_record_session_wf hwf h).2.1

/-- `parse.Input.expr_record` preserves `self'.env = self.env` (reusing
`SessionCore.parse_input_expr_record_session_wf`). -/
theorem parse_input_expr_record_name_intern_frames
    {self self' : Kernel.parse.Input} {idx : Kernel.ingest.Index}
    {expr : Kernel.ingest.ExprRecord}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (h : Kernel.parse.Input.expr_record self idx expr = .ok (r, self')) :
    self'.env = self.env :=
  (parse_input_expr_record_session_wf hwf h).2.1

/-! ## Section 3: Compact Activation, `begin_read`, One-Shot Release, `trim_pass`, and Views -/

/-- `env.Environment.enable_compact_name_intern` preserves empty-undo frames `[]`, and is a
no-op whenever `compact_name_intern` is already `some`. -/
theorem env_enable_compact_name_intern_frames
    {e e' : Kernel.env.Environment} {names_est : Std.Usize}
    (h : Kernel.env.Environment.enable_compact_name_intern e names_est = .ok e') :
    (SessionNameInternFrames e.name_intern [] → SessionNameInternFrames e'.name_intern []) ∧
    (e.compact_name_intern.isSome → e' = e) := by
  unfold Kernel.env.Environment.enable_compact_name_intern at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases if_eq_ok_ni h with ⟨hnone, h⟩ | ⟨_, h⟩
      · rcases bind_eq_ok h with ⟨m1, hm1, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        cases Result.ok_injective h
        refine ⟨fun _ => (storage_map_default_pred_inv
          (P := fun (d : Std.U32) b => d.val < b) (b := 0) hm1).2, fun hsome => ?_⟩
        cases hc : e.compact_name_intern with
        | none => rw [hc] at hsome; cases hsome
        | some _ => rw [hc] at hnone; simp [core.option.Option.is_none] at hnone
      · cases Result.ok_injective h; exact ⟨fun h0 => h0, fun _ => rfl⟩
    · cases Result.ok_injective h; exact ⟨fun h0 => h0, fun _ => rfl⟩
  · cases Result.ok_injective h; exact ⟨fun h0 => h0, fun _ => rfl⟩

/-- `env.Environment.reserve_for_export` preserves `name_intern` and `compact_name_intern`
identically when `track_all_displays = true` (hence any `bounds`), and preserves empty-undo
frames `[]` for any `track_all_displays`. -/
theorem env_reserve_for_export_name_intern_frames
    {e e' : Kernel.env.Environment} {nodes : Std.Usize} {track_all_displays : Bool}
    (h : Kernel.env.Environment.reserve_for_export e nodes track_all_displays = .ok e') :
    (track_all_displays = true →
      e'.name_intern = e.name_intern ∧ e'.compact_name_intern = e.compact_name_intern) ∧
    (SessionNameInternFrames e.name_intern [] → SessionNameInternFrames e'.name_intern []) := by
  unfold Kernel.env.Environment.reserve_for_export at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h; exact ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => h0⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h; exact ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => h0⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases track_all_displays with
      | true =>
        simp only [ite_true] at h
        rcases bind_eq_ok h with ⟨m1, hm1, h⟩
        have hm1Eq : m1 = e.name_intern := storage_map_reserve_pred_inv hm1
        rcases bind_eq_ok h with ⟨⟨_, nback⟩, hnmut, h⟩
        rcases bind_eq_ok h with ⟨m3, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, dback⟩, hdmut, h⟩
        rcases bind_eq_ok h with ⟨m5, _, h⟩
        cases Result.ok_injective h
        rcases name_map_mut_fields_ni hnmut m3 with ⟨hni1, hcni1⟩
        rcases decls_mut_fields_ni hdmut m5 with ⟨hni2, hcni2⟩
        have hni : (dback m5).name_intern = e.name_intern := by
          rw [hni2, hni1, hm1Eq]
        have hcni : (dback m5).compact_name_intern = e.compact_name_intern := by
          rw [hcni2, hcni1]
        exact ⟨fun _ => ⟨hni, hcni⟩, fun hf => by rw [hni]; exact hf⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        rcases bind_eq_ok h with ⟨e1, hen, h⟩
        rcases bind_eq_ok h with ⟨⟨_, dback⟩, hdmut, h⟩
        rcases bind_eq_ok h with ⟨m2, _, h⟩
        cases Result.ok_injective h
        rcases decls_mut_fields_ni hdmut m2 with ⟨hni2, _⟩
        refine ⟨fun ht => (by cases ht), fun hf => ?_⟩
        rw [hni2]
        exact (env_enable_compact_name_intern_frames hen).1 hf

/-- `parse.Input.begin_read` preserves `env.name_intern` and `env.compact_name_intern`
identically under the sufficient guard `drop_ingest = false ∨ (size = none ∧ self.transaction.isSome)`,
and preserves empty-undo frames `[]` unconditionally. -/
theorem parse_input_begin_read_name_intern_frames
    {self self' : Kernel.parse.Input} {size : Option Std.U64} {drop_ingest : Bool}
    {r : core.result.Result (Bool × Bool) (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.Input.begin_read self size drop_ingest = .ok (r, self')) :
    ((drop_ingest = false ∨ (size = none ∧ self.transaction.isSome)) →
      self'.env.name_intern = self.env.name_intern ∧
      self'.env.compact_name_intern = self.env.compact_name_intern) ∧
    (SessionNameInternFrames self.env.name_intern [] →
      SessionNameInternFrames self'.env.name_intern []) := by
  unfold Kernel.parse.Input.begin_read at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => h0⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨self1, h1, h⟩
    rcases bind_eq_ok h with ⟨mono, _, h⟩
    have henvEq : self'.env = self1.env := by
      rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
      · cases size with
        | none =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
        | some _ =>
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
      · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; rfl
    rw [henvEq]
    cases size with
    | none =>
      cases drop_ingest with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h1
        cases Result.ok_injective h1
        exact ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => h0⟩
      | true =>
        simp only [ite_true] at h1
        rcases bind_eq_ok h1 with ⟨e1, he1, h1⟩
        cases Result.ok_injective h1
        rcases if_eq_ok_ni he1 with ⟨htx, he1⟩ | ⟨_, he1⟩
        · refine ⟨fun hcond => ?_, fun hf => (env_enable_compact_name_intern_frames he1).1 hf⟩
          rcases hcond with hfalse | ⟨_, hsome⟩
          · cases hfalse
          · cases htx0 : self.transaction with
            | none => rw [htx0] at hsome; cases hsome
            | some _ => rw [htx0] at htx; simp [core.option.Option.is_none] at htx
        · cases Result.ok_injective he1
          exact ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => h0⟩
    | some size1 =>
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      rcases bind_eq_ok h1 with ⟨_, _, h1⟩
      rcases bind_eq_ok h1 with ⟨e1, hres, h1⟩
      cases Result.ok_injective h1
      rcases env_reserve_for_export_name_intern_frames hres with ⟨htrue, hempty⟩
      refine ⟨fun hcond => ?_, hempty⟩
      rcases hcond with hfalse | ⟨hnone, _⟩
      · subst hfalse
        exact htrue rfl
      · cases hnone

/-- `env.Environment.drop_intern_for_checking` unconditionally resets `name_intern` to an empty
map (frames `[]`) and `compact_name_intern = none`. -/
theorem env_drop_intern_for_checking_name_intern_frames
    {e e' : Kernel.env.Environment}
    (h : Kernel.env.Environment.drop_intern_for_checking e = .ok e') :
    SessionNameInternFrames e'.name_intern [] ∧ e'.compact_name_intern = none := by
  unfold Kernel.env.Environment.drop_intern_for_checking at h
  rcases bind_eq_ok h with ⟨m, hm, h⟩
  cases Result.ok_injective h
  exact ⟨(storage_map_default_pred_inv (P := fun (d : Std.U32) b => d.val < b) (b := 0) hm).2, rfl⟩

/-- `parse.Input.release_ingest_tables` unconditionally resets `env.name_intern` to an empty
map (frames `[]`) and `env.compact_name_intern = none`. -/
theorem parse_input_release_ingest_tables_name_intern_frames
    {self self' : Kernel.parse.Input}
    (h : Kernel.parse.Input.release_ingest_tables self = .ok self') :
    SessionNameInternFrames self'.env.name_intern [] ∧
    self'.env.compact_name_intern = none := by
  unfold Kernel.parse.Input.release_ingest_tables at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨e, he, h⟩
  cases Result.ok_injective h
  exact env_drop_intern_for_checking_name_intern_frames he

/-- `env.Environment.trim_pass` leaves `name_intern` and `compact_name_intern` unchanged
whenever `e.name_intern.flat = none`. -/
theorem env_trim_pass_name_intern_eq
    {e e' : Kernel.env.Environment} {budget budget' : Kernel.parse.pages.Budget}
    (hflat : e.name_intern.flat = none)
    (h : Kernel.env.Environment.trim_pass e budget = .ok (e', budget')) :
    e'.name_intern = e.name_intern ∧ e'.compact_name_intern = e.compact_name_intern := by
  unfold Kernel.env.Environment.trim_pass at h
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, m⟩, hvis, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, -⟩
  have hmEq : m = e.name_intern := by
    unfold Kernel.parse.pages.Budget.visit at hvis
    dsimp only [Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair] at hvis
    rcases bind_eq_ok hvis with ⟨⟨o, pback⟩, hpm, hvis⟩
    unfold Kernel.storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut at hpm
    rw [hflat] at hpm
    rcases Prod.mk.inj (Result.ok_injective hpm) with ⟨rfl, rfl⟩
    rcases bind_eq_ok hvis with ⟨s, hs, hvis⟩
    cases Result.ok_injective hs
    rcases if_eq_ok_ni hvis with ⟨_, hvis⟩ | ⟨_, hvis⟩
    · rcases bind_eq_ok hvis with ⟨o1, _, hvis⟩
      cases o1 with
      | none => rcases Prod.mk.inj (Result.ok_injective hvis) with ⟨-, rfl⟩; rfl
      | some _ =>
        rcases bind_eq_ok hvis with ⟨_, _, hvis⟩
        rcases bind_eq_ok hvis with ⟨_, _, hvis⟩
        rcases Prod.mk.inj (Result.ok_injective hvis) with ⟨-, rfl⟩; rfl
    · rcases Prod.mk.inj (Result.ok_injective hvis) with ⟨-, rfl⟩; rfl
  exact ⟨hmEq, rfl⟩

private theorem replace_view_declaration_fields_ni
    {e e' : Kernel.env.Environment} {d : alloc.sync.Arc Kernel.env.Decl}
    (h : Kernel.env.Environment.replace_view_declaration e d = .ok e') :
    e'.name_intern = e.name_intern ∧
    e'.compact_name_intern = e.compact_name_intern ∧
    e'.names = e.names := by
  unfold Kernel.env.Environment.replace_view_declaration at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl⟩

private theorem restore_partial_definitions_loop_fields_ni :
    ∀ (iter : alloc.vec.drain.Drain (alloc.sync.Arc Kernel.env.Decl) alloc.alloc.Global)
      (e e' : Kernel.env.Environment),
      Kernel.parse.views.ModuleViews.restore_partial_definitions_loop iter e = .ok e' →
      e'.name_intern = e.name_intern ∧
      e'.compact_name_intern = e.compact_name_intern ∧
      e'.names = e.names := by
  partial_induct Kernel.parse.views.ModuleViews.restore_partial_definitions_loop
  intro loop ih iter e e' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
  | some d =>
    rcases bind_eq_ok h with ⟨e1, hrep, h⟩
    rcases replace_view_declaration_fields_ni hrep with ⟨hni1, hcni1, hn1⟩
    rcases ih iter1 e1 e' h with ⟨hni2, hcni2, hn2⟩
    exact ⟨hni2.trans hni1, hcni2.trans hcni1, hn2.trans hn1⟩

private theorem module_views_restore_partial_fields_ni
    {mv mv' : Kernel.parse.views.ModuleViews} {e e' : Kernel.env.Environment}
    (h : Kernel.parse.views.ModuleViews.restore_partial_definitions mv e = .ok (mv', e')) :
    e'.name_intern = e.name_intern ∧
    e'.compact_name_intern = e.compact_name_intern ∧
    e'.names = e.names := by
  unfold Kernel.parse.views.ModuleViews.restore_partial_definitions at h
  rcases bind_eq_ok h with ⟨⟨iter, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨e1, hloop, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
  exact restore_partial_definitions_loop_fields_ni iter e e1 hloop

private theorem refresh_context_env_eq_ni
    {self self' : Kernel.parse.Input} {force : Bool}
    (h : Kernel.parse.views.Input.refresh_context self force = .ok self') :
    self'.env = self.env := by
  unfold Kernel.parse.views.Input.refresh_context at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    cases Result.ok_injective h; rfl
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h; rfl
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h; rfl

private theorem clear_checking_stores_for_mask_env_eq_ni
    {self self' : Kernel.parse.Input}
    (h : Kernel.parse.transaction.Input.clear_checking_stores_for_mask self = .ok self') :
    self'.env = self.env := by
  unfold Kernel.parse.transaction.Input.clear_checking_stores_for_mask at h
  exact refresh_context_env_eq_ni h

private theorem clear_dependencies_env_eq_ni
    {self self' : Kernel.parse.Input}
    (h : Kernel.parse.Input.clear_dependencies self = .ok self') :
    self'.env = self.env := by
  unfold Kernel.parse.Input.clear_dependencies at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h; rfl

private theorem select_partial_axioms_loop0_fields_ni (current : Std.U32) (s : Str) :
    ∀ (iter : core.slice.iter.Iter (Std.U32 × Std.U32))
      (mv : Kernel.parse.views.ModuleViews) (e : Kernel.env.Environment)
      (r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic))
      (mv' : Kernel.parse.views.ModuleViews) (e' : Kernel.env.Environment),
      Kernel.parse.views.ModuleViews.select_partial_axioms_loop0 iter mv e current s =
        .ok (r, mv', e') →
      e'.name_intern = e.name_intern ∧
      e'.compact_name_intern = e.compact_name_intern ∧
      e'.names = e.names := by
  partial_induct Kernel.parse.views.ModuleViews.select_partial_axioms_loop0
  intro loop ih iter mv e r mv' e' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨⟨o, iter1⟩, _, h⟩
  cases o with
  | none =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
    rcases Prod.mk.inj hrest with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | some p =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨r0, _, h⟩
    cases r0 with
    | Err _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
      rcases Prod.mk.inj hrest with ⟨-, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    | Ok val =>
      rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
        rcases Prod.mk.inj hrest with ⟨-, rfl⟩
        exact ⟨rfl, rfl, rfl⟩
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases bind_eq_ok h with ⟨r1, _, h⟩
          cases r1 with
          | Err _ =>
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
            rcases Prod.mk.inj hrest with ⟨-, rfl⟩
            exact ⟨rfl, rfl, rfl⟩
          | Ok val1 =>
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨r2, _, h⟩
            cases r2 with
            | Err _ =>
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
              rcases Prod.mk.inj hrest with ⟨-, rfl⟩
              exact ⟨rfl, rfl, rfl⟩
            | Ok val2 =>
              rcases bind_eq_ok h with ⟨d, _, h⟩
              rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
              · rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases bind_eq_ok h with ⟨e1, hrep, h⟩
                rcases replace_view_declaration_fields_ni hrep with ⟨hni1, hcni1, hn1⟩
                rcases ih iter1 _ e1 r mv' e' h with ⟨hni2, hcni2, hn2⟩
                exact ⟨hni2.trans hni1, hcni2.trans hcni1, hn2.trans hn1⟩
              · rcases bind_eq_ok h with ⟨_, _, h⟩
                rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
                rcases Prod.mk.inj hrest with ⟨-, rfl⟩
                exact ⟨rfl, rfl, rfl⟩
        · rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hrest⟩
          rcases Prod.mk.inj hrest with ⟨-, rfl⟩
          exact ⟨rfl, rfl, rfl⟩

/-- `parse.views.Input.restore_partial_definitions` leaves `env.name_intern`,
`env.compact_name_intern`, and `sessionArenaLen env.names` unchanged. -/
theorem parse_views_restore_partial_definitions_name_intern_eq
    {self self' : Kernel.parse.Input}
    (h : Kernel.parse.views.Input.restore_partial_definitions self = .ok self') :
    self'.env.name_intern = self.env.name_intern ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names := by
  unfold Kernel.parse.views.Input.restore_partial_definitions at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨⟨_, e⟩, hmv, h⟩
    rcases module_views_restore_partial_fields_ni hmv with ⟨hni, hcni, hn⟩
    have he' : self'.env = e := clear_checking_stores_for_mask_env_eq_ni h
    rw [he']
    exact ⟨hni, hcni, congrArg sessionArenaLen hn⟩
  · cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl⟩

/-- `parse.views.Input.enter_module_view` leaves `env.name_intern`,
`env.compact_name_intern`, and `sessionArenaLen env.names` unchanged. -/
theorem parse_views_enter_module_view_name_intern_eq
    {self self' : Kernel.parse.Input} {module : Std.U32} {modName : Str}
    {imports : Slice Std.U32} {partial_axioms : Slice (Std.U32 × Std.U32)}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.views.Input.enter_module_view self module modName imports partial_axioms =
      .ok (r, self')) :
    self'.env.name_intern = self.env.name_intern ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names := by
  unfold Kernel.parse.views.Input.enter_module_view at h
  rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨s, hs, h⟩
      cases s with
      | inr p =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        have hp : p.2 = self := by
          rcases if_eq_ok_ni hs with ⟨_, hs⟩ | ⟨_, hs⟩
          · cases Result.ok_injective hs
          · rcases bind_eq_ok hs with ⟨_, _, hs⟩
            rcases if_eq_ok_ni hs with ⟨_, hs⟩ | ⟨_, hs⟩
            · cases Result.ok_injective hs
            · rcases bind_eq_ok hs with ⟨_, _, hs⟩
              cases Sum.inr.inj (Result.ok_injective hs); rfl
        rw [hp]; exact ⟨rfl, rfl, rfl⟩
      | inl _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
        · rcases bind_eq_ok h with ⟨⟨r0, mv⟩, _, h⟩
          cases r0 with
          | Err _ =>
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            exact ⟨rfl, rfl, rfl⟩
          | Ok val =>
            rcases bind_eq_ok h with ⟨⟨r1, mv1, e⟩, hspa, h⟩
            unfold Kernel.parse.views.ModuleViews.select_partial_axioms at hspa
            rcases bind_eq_ok hspa with ⟨_, _, hspa⟩
            rcases bind_eq_ok hspa with ⟨_, _, hspa⟩
            rcases select_partial_axioms_loop0_fields_ni _ _ _ _ _ r1 mv1 e hspa with
              ⟨hni1, hcni1, hn1⟩
            rcases bind_eq_ok h with ⟨⟨selected, c⟩, _, h⟩
            cases selected with
            | Ok _ =>
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
              · rcases bind_eq_ok h with ⟨self1, h1, h⟩
                rcases bind_eq_ok h with ⟨self2, h2, h⟩
                rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
                have he1 : self1.env = e := clear_checking_stores_for_mask_env_eq_ni h1
                have he2 : self2.env = e := (clear_dependencies_env_eq_ni h2).trans he1
                rw [he2]; exact ⟨hni1, hcni1, congrArg sessionArenaLen hn1⟩
              · rcases bind_eq_ok h with ⟨self1, h1, h⟩
                rcases bind_eq_ok h with ⟨self2, h2, h⟩
                rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
                have he1 : self1.env = e := refresh_context_env_eq_ni h1
                have he2 : self2.env = e := (clear_dependencies_env_eq_ni h2).trans he1
                rw [he2]; exact ⟨hni1, hcni1, congrArg sessionArenaLen hn1⟩
            | Err _ =>
              rcases bind_eq_ok h with ⟨⟨_, e1⟩, hrest, h⟩
              rcases bind_eq_ok h with ⟨_, _, h⟩
              rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
              rcases module_views_restore_partial_fields_ni hrest with ⟨hni2, hcni2, hn2⟩
              exact ⟨hni2.trans hni1, hcni2.trans hcni1,
                congrArg sessionArenaLen (hn2.trans hn1)⟩

/-- `parse.views.Input.enter_root_view` leaves `env.name_intern`,
`env.compact_name_intern`, and `sessionArenaLen env.names` unchanged. -/
theorem parse_views_enter_root_view_name_intern_eq
    {self self' : Kernel.parse.Input} {module : Std.U32} {modName : Str}
    {imports : Slice Std.U32} {partial_axioms : Slice (Std.U32 × Std.U32)}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (h : Kernel.parse.views.Input.enter_root_view self module modName imports partial_axioms =
      .ok (r, self')) :
    self'.env.name_intern = self.env.name_intern ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names := by
  unfold Kernel.parse.views.Input.enter_root_view at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | Ok _ =>
    rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨rfl, rfl, rfl⟩
      · rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hemv, h⟩
        rcases parse_views_enter_module_view_name_intern_eq hemv with ⟨hni, hcni, hlen⟩
        cases r1 with
        | Ok _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨hni, hcni, hlen⟩
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨hni, hcni, hlen⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨rfl, rfl, rfl⟩

/-! ## Section 4: Flush-Free Transaction Suppliers -/

/-- `env.Environment.begin_transaction` preserves `SessionNameInternFrames` on error and
pushes `n.val = sessionArenaLen e'.names` on success, carrying every premise and output of
`env_begin_transaction_session_wf`. -/
theorem env_begin_transaction_name_intern_wf (w64 : System.Platform.numBits = 64)
    {e e' : Kernel.env.Environment}
    {r : core.result.Result Std.Usize (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds : List Nat}
    (hn : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names)
    (hk : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e.name_keys)
    (hfn : SessionArenaFlatOK e.names) (hfk : SessionArenaFlatOK e.name_keys)
    (hni : SessionMapValuesBounded e.name_intern (sessionArenaLen e.names))
    (hniF : SessionNameInternFrames e.name_intern bounds)
    (h : Kernel.env.Environment.begin_transaction e = .ok (r, e')) :
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e'.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e'.name_keys ∧
    SessionArenaFlatOK e'.names ∧ SessionArenaFlatOK e'.name_keys ∧
    sessionArenaLen e'.names = sessionArenaLen e.names ∧
    sessionArenaLen e'.name_keys = sessionArenaLen e.name_keys ∧
    SessionMapValuesBounded e'.name_intern (sessionArenaLen e'.names) ∧
    e'.compact_name_intern = none ∧ e'.written = e.written ∧
    (∀ n, r = .Ok n →
      n.val = sessionArenaLen e'.names ∧
      SessionMapRollbackBounded e'.name_intern n.val ∧
      SessionNameInternFrames e'.name_intern (bounds ++ [n.val])) ∧
    (∀ err, r = .Err err → SessionNameInternFrames e'.name_intern bounds) := by
  rcases env_begin_transaction_session_wf w64 hn hk hfn hfk hni h with
    ⟨hn', hk', hfn', hfk', hlenN', hlenK', hni', hcni', hwr', hok⟩
  have hframes :
      (∀ n, r = .Ok n → SessionNameInternFrames e'.name_intern (bounds ++ [n.val])) ∧
      (∀ err, r = .Err err → SessionNameInternFrames e'.name_intern bounds) := by
    unfold Kernel.env.Environment.begin_transaction at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨fun _ hEq => (by cases hEq), fun _ _ => hniF⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        exact ⟨fun _ hEq => (by cases hEq), fun _ _ => hniF⟩
      · rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨m4, hbeg, h⟩
        rcases bind_eq_ok h with ⟨n0, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        refine ⟨fun n hEq => ?_, fun _ hEq => (by cases hEq)⟩
        cases core.result.Result.Ok.inj hEq
        have hnVal : n0.val = sessionArenaLen e.names := by
          have h1 := (hok n0 rfl).1
          exact h1.trans hlenN'
        rw [hnVal]
        have hniP : SessionMapPredBounded (fun (d : Std.U32) b => d.val < b)
            e.name_intern (sessionArenaLen e.names) := ⟨hni.2, hni.1⟩
        exact (storage_map_begin_pred_inv (P := fun (d : Std.U32) b => d.val < b)
          hniP hniF hbeg).2
  exact ⟨hn', hk', hfn', hfk', hlenN', hlenK', hni', hcni', hwr',
    fun n hokEq =>
      let ⟨h1, h2⟩ := hok n hokEq
      ⟨h1, h2, hframes.1 n hokEq⟩,
    hframes.2⟩

/-- `env.Environment.commit_transaction` pops the top `SessionNameInternFrames` entry while
preserving the live `SessionMapValuesBounded` bound and all unchanged environment fields. -/
theorem env_commit_transaction_name_intern_wf
    {e e' : Kernel.env.Environment} {bound b_top : Nat} {bs : List Nat}
    (hni : SessionMapValuesBounded e.name_intern bound)
    (hniF : SessionNameInternFrames e.name_intern (bs ++ [b_top]))
    (h : Kernel.env.Environment.commit_transaction e = .ok e') :
    e'.names = e.names ∧
    e'.name_keys = e.name_keys ∧
    SessionMapValuesBounded e'.name_intern bound ∧
    SessionNameInternFrames e'.name_intern bs ∧
    e'.compact_name_intern = e.compact_name_intern ∧
    e'.written = e.written := by
  unfold Kernel.env.Environment.commit_transaction at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨m4, hcom, h⟩
  cases Result.ok_injective h
  have hniP : SessionMapPredBounded (fun (d : Std.U32) b => d.val < b) e.name_intern bound :=
    ⟨hni.2, hni.1⟩
  rcases storage_map_commit_pred_inv (P := fun (d : Std.U32) b => d.val < b)
      hniP hniF hcom with ⟨hni', hniF'⟩
  exact ⟨rfl, rfl, ⟨hni'.2, hni'.1⟩, hniF', rfl, rfl⟩

/-- `env.Environment.rollback_transaction` replacing only `hni` by
`SessionNameInternFrames e.name_intern (bs ++ [names_cut.val])`, preserving all outer frames
`bs` and keeping `hcni` explicit. -/
theorem env_rollback_transaction_name_intern_wf (w64 : System.Platform.numBits = 64)
    {e e' : Kernel.env.Environment} {names_cut : Std.Usize} {bs : List Nat}
    (hn : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names)
    (hk : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e.name_keys)
    (hfn : SessionArenaFlatOK e.names) (hfk : SessionArenaFlatOK e.name_keys)
    (hlen : sessionArenaLen e.name_keys = sessionArenaLen e.names)
    (hpos : 0 < names_cut.val) (hle : names_cut.val ≤ sessionArenaLen e.names)
    (hniF : SessionNameInternFrames e.name_intern (bs ++ [names_cut.val]))
    (hcni : OptionCompactNameInternWF e.compact_name_intern names_cut.val)
    (h : Kernel.env.Environment.rollback_transaction e names_cut = .ok e') :
    SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e'.names ∧
    SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e'.name_keys ∧
    SessionArenaFlatOK e'.names ∧ SessionArenaFlatOK e'.name_keys ∧
    sessionArenaLen e'.names = names_cut.val ∧
    sessionArenaLen e'.name_keys = names_cut.val ∧
    0 < sessionArenaLen e'.names ∧
    SessionMapValuesBounded e'.name_intern (sessionArenaLen e'.names) ∧
    OptionCompactNameInternWF e'.compact_name_intern (sessionArenaLen e'.names) ∧
    e'.written = e.written ∧
    SessionNameInternFrames e'.name_intern bs ∧
    e'.compact_name_intern = e.compact_name_intern := by
  have hni : SessionMapRollbackBounded e.name_intern names_cut.val :=
    session_map_pred_frames_to_rollback_bounded hniF
  rcases env_rollback_transaction_session_wf w64 hn hk hfn hfk hlen hpos hle hni hcni h with
    ⟨hn', hk', hfn', hfk', hlenN', hlenK', hpos', hni', hcni', hwr'⟩
  have houter : SessionNameInternFrames e'.name_intern bs ∧
      e'.compact_name_intern = e.compact_name_intern := by
    unfold Kernel.env.Environment.rollback_transaction at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨m4, hrb, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    cases Result.ok_injective h
    exact ⟨(storage_map_rollback_pred_inv (P := fun (d : Std.U32) b => d.val < b)
      lawfulEq_nameKey hniF hrb).2, rfl⟩
  exact ⟨hn', hk', hfn', hfk', hlenN', hlenK', hpos', hni', hcni', hwr', houter.1, houter.2⟩

/-- `parse.transaction.Input.checkpoint_after_flush` preserves `SessionNameInternFrames` on
error and pushes `cp.names.val = sessionArenaLen self'.env.names` on success, carrying every
premise and output of `parse_transaction_checkpoint_after_flush_session_wf`. -/
theorem parse_transaction_checkpoint_after_flush_name_intern_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {owner : Option Std.U64}
    {r : core.result.Result Kernel.parse.transaction.Checkpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds : List Nat}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hniF : SessionNameInternFrames self.env.name_intern bounds)
    (h : Kernel.parse.transaction.Input.checkpoint_after_flush self owner = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written ∧
    (∀ cp, r = .Ok cp →
      cp.names.val = sessionArenaLen self'.env.names ∧
      0 < cp.names.val ∧
      self'.env.compact_name_intern = none ∧
      cp.views.current = self.views.current ∧
      SessionMapRollbackBounded self'.env.name_intern cp.names.val ∧
      SessionIndexMapRollbackBounded self'.names cp.names.val ∧
      SessionNameInternFrames self'.env.name_intern (bounds ++ [cp.names.val])) ∧
    (∀ err, r = .Err err →
      SessionNameInternFrames self'.env.name_intern bounds ∧
      self'.env.compact_name_intern = self.env.compact_name_intern) := by
  rcases parse_transaction_checkpoint_after_flush_session_wf w64 hwf hfn hfk h with
    ⟨hwf', hfn', hfk', hclq', hwr', hok⟩
  have hframes :
      (∀ cp, r = .Ok cp →
        SessionNameInternFrames self'.env.name_intern (bounds ++ [cp.names.val])) ∧
      (∀ err, r = .Err err →
        SessionNameInternFrames self'.env.name_intern bounds ∧
        self'.env.compact_name_intern = self.env.compact_name_intern) := by
    unfold Kernel.parse.transaction.Input.checkpoint_after_flush at h
    rcases bind_eq_ok h with ⟨r0, _, h⟩
    cases r0 with
    | Err _ =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨fun _ hEq => (by cases hEq), fun _ _ => ⟨hniF, rfl⟩⟩
    | Ok val =>
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨r1, e⟩, hbeg, h⟩
      rcases env_begin_transaction_name_intern_wf w64 hwf.1 hwf.2.1 hfn hfk hwf.2.2.2.2.2.2.2.1
          hniF hbeg with ⟨_, _, _, _, _, _, _, _, _, hbegOk, hbegErr⟩
      cases r1 with
      | Err err1 =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        have hcniEq : e.compact_name_intern = self.env.compact_name_intern := by
          unfold Kernel.env.Environment.begin_transaction at hbeg
          rcases bind_eq_ok hbeg with ⟨_, _, hbeg⟩
          rcases bind_eq_ok hbeg with ⟨_, _, hbeg⟩
          rcases if_eq_ok_ni hbeg with ⟨_, hbeg⟩ | ⟨_, hbeg⟩
          · rcases bind_eq_ok hbeg with ⟨_, _, hbeg⟩
            rcases Prod.mk.inj (Result.ok_injective hbeg) with ⟨-, rfl⟩; rfl
          · rcases bind_eq_ok hbeg with ⟨_, _, hbeg⟩
            rcases if_eq_ok_ni hbeg with ⟨_, hbeg⟩ | ⟨_, hbeg⟩
            · rcases bind_eq_ok hbeg with ⟨_, _, hbeg⟩
              rcases Prod.mk.inj (Result.ok_injective hbeg) with ⟨-, rfl⟩; rfl
            · rcases bind_eq_ok hbeg with ⟨⟨_, _⟩, _, hbeg⟩
              rcases bind_eq_ok hbeg with ⟨_, _, hbeg⟩
              rcases bind_eq_ok hbeg with ⟨⟨_, _⟩, _, hbeg⟩
              rcases bind_eq_ok hbeg with ⟨_, _, hbeg⟩
              rcases bind_eq_ok hbeg with ⟨⟨_, _⟩, _, hbeg⟩
              rcases bind_eq_ok hbeg with ⟨_, _, hbeg⟩
              rcases bind_eq_ok hbeg with ⟨⟨_, _⟩, _, hbeg⟩
              rcases bind_eq_ok hbeg with ⟨_, _, hbeg⟩
              rcases bind_eq_ok hbeg with ⟨_, _, hbeg⟩
              rcases bind_eq_ok hbeg with ⟨_, _, hbeg⟩
              rcases Prod.mk.inj (Result.ok_injective hbeg) with ⟨hres, -⟩
              cases hres
        exact ⟨fun _ hEq => (by cases hEq), fun _ _ => ⟨hbegErr err1 rfl, hcniEq⟩⟩
      | Ok val1 =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        refine ⟨fun cp hEq => ?_, fun _ hEq => (by cases hEq)⟩
        cases core.result.Result.Ok.inj hEq
        exact (hbegOk val1 rfl).2.2
  exact ⟨hwf', hfn', hfk', hclq', hwr',
    fun cp hcp =>
      let ⟨h1, h2, h3, h4, h5, h6⟩ := hok cp hcp
      ⟨h1, h2, h3, h4, h5, h6, hframes.1 cp hcp⟩,
    hframes.2⟩

private theorem clear_checking_stores_env_eq_ni
    {self self' : Kernel.parse.Input}
    (h : Kernel.parse.transaction.Input.clear_checking_stores self = .ok self') :
    self'.env = self.env := by
  unfold Kernel.parse.transaction.Input.clear_checking_stores at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h; rfl

private theorem forget_fingerprints_env_eq_ni
    {self self' : Kernel.parse.Input}
    (h : Kernel.declaration.identical.Input.forget_fingerprints self = .ok self') :
    self'.env = self.env := by
  unfold Kernel.declaration.identical.Input.forget_fingerprints at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h; rfl

private theorem parse_transaction_rollback_name_intern_post_ni (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs : List Nat}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hpos : 0 < cp.names.val) (hle : cp.names.val ≤ sessionArenaLen self.env.names)
    (hniF : SessionNameInternFrames self.env.name_intern (bs ++ [cp.names.val]))
    (hcni : OptionCompactNameInternWF self.env.compact_name_intern cp.names.val)
    (h : Kernel.parse.transaction.Input.rollback self cp = .ok (r, self')) :
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    (r = .Ok () → SessionNameInternFrames self'.env.name_intern bs) := by
  unfold Kernel.parse.transaction.Input.rollback at h
  rcases bind_eq_ok h with ⟨r0, _, h⟩
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨rfl, fun hok => (by cases hok)⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨self1, hcs, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨self2, hff, h⟩
    rcases bind_eq_ok h with ⟨e, he, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨self3, hrc, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    have he1 := clear_checking_stores_env_eq_ni hcs
    have he2 := forget_fingerprints_env_eq_ni hff
    have hen2 : self2.env = self.env := he2.trans he1
    rw [hen2] at he
    rcases env_rollback_transaction_name_intern_wf w64 hwf.1 hwf.2.1 hfn hfk hwf.2.2.1
        hpos hle hniF hcni he with ⟨_, _, _, _, _, _, _, _, _, _, houter, hcniEq⟩
    have hen3 : self3.env = e := refresh_context_env_eq_ni hrc
    rw [hen3]
    exact ⟨hcniEq, fun _ => houter⟩

/-- `parse.transaction.Input.rollback` replacing only `hni` by
`SessionNameInternFrames self.env.name_intern (bs ++ [cp.names.val])`, carrying every other
lifecycle premise and output (keeping `hcni`, `him`, and `hcop` explicit; checkpoint-token pairing remains an external driver obligation)
and explicitly exposing both `Err` and `Ok` arms. -/
theorem parse_transaction_rollback_name_intern_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs : List Nat}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hpos : 0 < cp.names.val) (hle : cp.names.val ≤ sessionArenaLen self.env.names)
    (hniF : SessionNameInternFrames self.env.name_intern (bs ++ [cp.names.val]))
    (hcni : OptionCompactNameInternWF self.env.compact_name_intern cp.names.val)
    (him : SessionIndexMapRollbackBounded self.names cp.names.val)
    (hcop : cp.views.current.isSome →
      ∀ copies',
        Kernel.storage.Map.rollback U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 self.views.copies = .ok copies' →
        SessionCopiesValuesBounded copies' cp.names.val)
    (h : Kernel.parse.transaction.Input.rollback self cp = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.env.written = self.env.written ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    (∀ err, r = .Err err →
      self' = self ∧ SessionNameInternFrames self'.env.name_intern (bs ++ [cp.names.val])) ∧
    (r = .Ok () →
      sessionArenaLen self'.env.names = cp.names.val ∧
      self'.clique = none ∧
      SessionNameInternFrames self'.env.name_intern bs) := by
  have hni : SessionMapRollbackBounded self.env.name_intern cp.names.val :=
    session_map_pred_frames_to_rollback_bounded hniF
  rcases parse_transaction_rollback_session_wf w64 hwf hfn hfk hpos hle hni hcni him hcop h with
    ⟨hwf', hfn', hfk', hwr', herr, hok⟩
  rcases parse_transaction_rollback_name_intern_post_ni w64 hwf hfn hfk hpos hle hniF hcni h with
    ⟨hcniEq, houter⟩
  exact ⟨hwf', hfn', hfk', hwr', hcniEq,
    fun err he => let hEq := herr err he; ⟨hEq, hEq ▸ hniF⟩,
    fun hrok =>
      let ⟨h1, h2⟩ := hok hrok
      ⟨h1, h2, houter hrok⟩⟩

/-- Combined `parse.transaction.Input.rollback` supplier replacing both `hni` and `hcop` by
`SessionNameInternFrames self.env.name_intern (bs ++ [cp.names.val])` and
`SessionViewsCopiesInv self (bs ++ [cp.names.val])`, carrying every remaining lifecycle premise
and output (keeping `hcni` and `him` explicit; checkpoint-token pairing remains an external driver obligation) and explicitly exposing both
`Err` and `Ok` arms. -/
theorem parse_transaction_rollback_name_intern_copies_wf (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs : List Nat}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hpos : 0 < cp.names.val) (hle : cp.names.val ≤ sessionArenaLen self.env.names)
    (hniF : SessionNameInternFrames self.env.name_intern (bs ++ [cp.names.val]))
    (hcni : OptionCompactNameInternWF self.env.compact_name_intern cp.names.val)
    (him : SessionIndexMapRollbackBounded self.names cp.names.val)
    (hinv : SessionViewsCopiesInv self (bs ++ [cp.names.val]))
    (h : Kernel.parse.transaction.Input.rollback self cp = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.env.written = self.env.written ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    (∀ err, r = .Err err →
      self' = self ∧
      SessionNameInternFrames self'.env.name_intern (bs ++ [cp.names.val]) ∧
      SessionViewsCopiesInv self' (bs ++ [cp.names.val])) ∧
    (r = .Ok () →
      sessionArenaLen self'.env.names = cp.names.val ∧
      self'.clique = none ∧
      SessionNameInternFrames self'.env.name_intern bs ∧
      SessionViewsCopiesInv self' bs) := by
  have hni : SessionMapRollbackBounded self.env.name_intern cp.names.val :=
    session_map_pred_frames_to_rollback_bounded hniF
  rcases parse_transaction_rollback_copies_wf w64 hwf hfn hfk hpos hle hni hcni him hinv h with
    ⟨hwf', hfn', hfk', hwr', herr, hok⟩
  rcases parse_transaction_rollback_name_intern_post_ni w64 hwf hfn hfk hpos hle hniF hcni h with
    ⟨hcniEq, houter⟩
  exact ⟨hwf', hfn', hfk', hwr', hcniEq,
    fun err he =>
      let ⟨hEq, hinv'⟩ := herr err he
      ⟨hEq, hEq ▸ hniF, hinv'⟩,
    fun hrok =>
      let ⟨h1, h2, hinv'⟩ := hok hrok
      ⟨h1, h2, houter hrok, hinv'⟩⟩

/-! ## Section 5: Flush, Checkpoint, and Commit Suppliers -/

/-- `parse.Input.flush` leaves `env.name_intern`, `env.compact_name_intern`, and
`sessionArenaLen env.names` unchanged, specializing
`SessionFinishRead.parse_input_flush_with_order_views_len` to `false`. -/
theorem parse_input_flush_name_intern_eq (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (h : Kernel.parse.Input.flush self = .ok (r, self')) :
    self'.env.name_intern = self.env.name_intern ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    sessionArenaLen self'.env.names = sessionArenaLen self.env.names :=
  let ⟨_, hlen, hni, hcni⟩ :=
    LeapRefinement.Reader.SessionFinishRead.parse_input_flush_with_order_views_len w64 hwf hfn hfk h
  ⟨hni, hcni, hlen⟩

/-- `parse.transaction.Input.checkpoint` extends `SessionNameInternFrames` with `cp.names.val`
on `Ok cp` and preserves `SessionNameInternFrames self'.env.name_intern bounds` and
`compact_name_intern` on `Err err`. -/
theorem parse_transaction_checkpoint_name_intern_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input}
    {r : core.result.Result Kernel.parse.transaction.Checkpoint
      (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds : List Nat}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hniF : SessionNameInternFrames self.env.name_intern bounds)
    (h : Kernel.parse.transaction.Input.checkpoint self = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written ∧
    (∀ cp, r = .Ok cp →
      cp.names.val = sessionArenaLen self'.env.names ∧
      0 < cp.names.val ∧
      self'.env.compact_name_intern = none ∧
      SessionMapRollbackBounded self'.env.name_intern cp.names.val ∧
      SessionIndexMapRollbackBounded self'.names cp.names.val ∧
      SessionNameInternFrames self'.env.name_intern (bounds ++ [cp.names.val])) ∧
    (∀ err, r = .Err err →
      SessionNameInternFrames self'.env.name_intern bounds ∧
      self'.env.compact_name_intern = self.env.compact_name_intern) := by
  unfold Kernel.parse.transaction.Input.checkpoint at h
  rcases bind_eq_ok h with ⟨⟨r0, self1⟩, hfl, h⟩
  rcases parse_input_flush_session_wf w64 hwf hfn hfk hfl with ⟨hwf1, hfn1, hfk1, hcl1, hwr1⟩
  rcases parse_input_flush_name_intern_eq w64 hwf hfn hfk hfl with ⟨hni1, hcni1, _⟩
  have hniF1 : SessionNameInternFrames self1.env.name_intern bounds := by rw [hni1]; exact hniF
  cases r0 with
  | Err _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨hwf1, hfn1, hfk1, hcl1, hwr1, fun _ hEq => (by cases hEq), fun _ _ => ⟨hniF1, hcni1⟩⟩
  | Ok _ =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases parse_transaction_checkpoint_after_flush_name_intern_inv w64 hwf1 hfn1 hfk1 hniF1 h with
      ⟨hwf2, hfn2, hfk2, hcl2, hwr2, hok2, herr2⟩
    exact ⟨hwf2, hfn2, hfk2, hcl2.trans hcl1, hwr2.trans hwr1,
      fun cp hcp =>
        let ⟨h1, h2, h3, _, h5, h6, h7⟩ := hok2 cp hcp
        ⟨h1, h2, h3, h5, h6, h7⟩,
      fun err herr =>
        let ⟨hf2, hc2⟩ := herr2 err herr
        ⟨hf2, hc2.trans hcni1⟩⟩

/-- `parse.transaction.Input.commit_checkpoint` pops the top `SessionNameInternFrames` entry
on `Ok ()`, preserves `SessionNameInternFrames self'.env.name_intern (bs ++ [b_top])` on
`Err err`, and leaves `compact_name_intern` unchanged on every normal return. -/
theorem parse_transaction_commit_checkpoint_name_intern_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {cp : Kernel.parse.transaction.Checkpoint}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bs : List Nat} {b_top : Nat}
    (hwf : SessionCoreWF self)
    (hfn : SessionArenaFlatOK self.env.names) (hfk : SessionArenaFlatOK self.env.name_keys)
    (hniF : SessionNameInternFrames self.env.name_intern (bs ++ [b_top]))
    (h : Kernel.parse.transaction.Input.commit_checkpoint self cp = .ok (r, self')) :
    SessionCoreWF self' ∧
    SessionArenaFlatOK self'.env.names ∧ SessionArenaFlatOK self'.env.name_keys ∧
    self'.clique = self.clique ∧ self'.env.written = self.env.written ∧
    self'.env.compact_name_intern = self.env.compact_name_intern ∧
    (r = .Ok () → SessionNameInternFrames self'.env.name_intern bs) ∧
    (∀ err, r = .Err err → SessionNameInternFrames self'.env.name_intern (bs ++ [b_top])) := by
  rcases parse_transaction_commit_checkpoint_session_wf w64 hwf hfn hfk h with
    ⟨hwf', hfn', hfk', hcl', hwr'⟩
  have hniArms :
      self'.env.compact_name_intern = self.env.compact_name_intern ∧
      (r = .Ok () → SessionNameInternFrames self'.env.name_intern bs) ∧
      (∀ err, r = .Err err → SessionNameInternFrames self'.env.name_intern (bs ++ [b_top])) := by
    unfold Kernel.parse.transaction.Input.commit_checkpoint at h
    rcases bind_eq_ok h with ⟨r0, _, h⟩
    cases r0 with
    | Err _ =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨rfl, fun hEq => (by cases hEq), fun _ _ => hniF⟩
    | Ok _ =>
      rcases bind_eq_ok h with ⟨cm, _, h⟩
      rcases bind_eq_ok h with ⟨s, hs, h⟩
      cases s with
      | inr p =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        have hp : (∃ e, p.1 = .Err e) ∧ p.2 = self := by
          rcases if_eq_ok_ni hs with ⟨_, hs⟩ | ⟨_, hs⟩
          · rcases bind_eq_ok hs with ⟨_, _, hs⟩
            rcases if_eq_ok_ni hs with ⟨_, hs⟩ | ⟨_, hs⟩
            · rcases bind_eq_ok hs with ⟨e, _, hs⟩
              cases Sum.inr.inj (Result.ok_injective hs)
              exact ⟨⟨e, rfl⟩, rfl⟩
            · cases Result.ok_injective hs
          · cases Result.ok_injective hs
        rcases hp with ⟨⟨e, he⟩, hself⟩
        rw [he, hself]
        exact ⟨rfl, fun hEq => (by cases hEq), fun _ _ => hniF⟩
      | inl _ =>
        rcases bind_eq_ok h with ⟨⟨r1, self1⟩, hfl, h⟩
        rcases parse_input_flush_session_wf w64 hwf hfn hfk hfl with ⟨hwf1, _, _, _, _⟩
        rcases parse_input_flush_name_intern_eq w64 hwf hfn hfk hfl with ⟨hni1, hcni1, _⟩
        have hniF1 : SessionNameInternFrames self1.env.name_intern (bs ++ [b_top]) := by
          rw [hni1]; exact hniF
        cases r1 with
        | Err _ =>
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
          exact ⟨hcni1, fun hEq => (by cases hEq), fun _ _ => hniF1⟩
        | Ok _ =>
          rcases bind_eq_ok h with ⟨self2, hself2, h⟩
          have hf2 : self2.env.name_intern = self1.env.name_intern ∧
              self2.env.compact_name_intern = self1.env.compact_name_intern := by
            rcases if_eq_ok_ni hself2 with ⟨_, hself2⟩ | ⟨_, hself2⟩
            · rcases parse_views_restore_partial_definitions_name_intern_eq hself2 with
                ⟨hni2, hcni2, _⟩
              exact ⟨hni2, hcni2⟩
            · cases Result.ok_injective hself2; exact ⟨rfl, rfl⟩
          have hniF2 : SessionNameInternFrames self2.env.name_intern (bs ++ [b_top]) := by
            rw [hf2.1]; exact hniF1
          have hniB2 : SessionMapValuesBounded self2.env.name_intern (sessionArenaLen self1.env.names) := by
            rw [hf2.1]; exact hwf1.2.2.2.2.2.2.2.1
          rcases bind_eq_ok h with ⟨e, he, h⟩
          rcases bind_eq_ok h with ⟨im, _, h⟩
          rcases bind_eq_ok h with ⟨im1, _, h⟩
          rcases bind_eq_ok h with ⟨im2, _, h⟩
          rcases bind_eq_ok h with ⟨mv, _, h⟩
          rcases env_commit_transaction_name_intern_wf hniB2 hniF2 he with
            ⟨_, _, _, hniFe, hcniFe, _⟩
          rcases bind_eq_ok h with ⟨self3, hself3, h⟩
          have he3 : self3.env = e := by
            rcases if_eq_ok_ni hself3 with ⟨_, hself3⟩ | ⟨_, hself3⟩
            · rcases bind_eq_ok hself3 with ⟨self4, hcd, hself3⟩
              have he4 := clear_dependencies_env_eq_ni hcd
              have he3' := refresh_context_env_eq_ni hself3
              exact he3'.trans he4
            · cases Result.ok_injective hself3; rfl
          have hcni3 : self3.env.compact_name_intern = self.env.compact_name_intern := by
            rw [he3, hcniFe, hf2.2, hcni1]
          have hniF3 : SessionNameInternFrames self3.env.name_intern bs := by
            rw [he3]; exact hniFe
          rcases if_eq_ok_ni h with ⟨_, h⟩ | ⟨_, h⟩
          · rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
            exact ⟨hcni3, fun _ => hniF3, fun _ hEq => (by cases hEq)⟩
          · rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
            exact ⟨hcni3, fun _ => hniF3, fun _ hEq => (by cases hEq)⟩
  exact ⟨hwf', hfn', hfk', hcl', hwr', hniArms.1, hniArms.2.1, hniArms.2.2⟩

end LeapRefinement.Reader
