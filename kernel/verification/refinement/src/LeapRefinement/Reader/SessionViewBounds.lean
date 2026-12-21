module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionLifecycle
public import LeapRefinement.Reader.SessionCopies
public import LeapRefinement.Reader.SessionNameIntern

/-!
# Arena Backing Soundness and Register-Bound Supply

Supplies handle bounds across `Kernel.parse.views.Input.view_declaration_name`,
`display` / `display_name`, and the direct callers of `ModuleViews.register`
(`register_artifact_declaration` and `register_installed`), together with the
arena backing invariant `SessionArenaBackingWF` that bounds successful lookups
in `verified_arena.Arena.try_get`, `Arena.index`, `Environment.name_key`,
`has_copy_component`, and `declaration.Input.valid_name`.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std
open Leap.Refinement.Fixpoint

/-! ## Backing invariant and arithmetic helpers -/

/-- Upper-bound backing invariant for a `Kernel.verified_arena.Arena T`: stored backing entries
never extend past the logical base length `a.base.deref.len`, excluding out-of-range hits in
`Base.get_with_tail` and `Base.get_packed`. -/
def SessionArenaBackingWF {T : Type _} (a : Kernel.verified_arena.Arena T) : Prop :=
  match a.base.deref.flat with
  | none => a.base.deref.values.val.length ≤ a.base.deref.len.val
  | some fl =>
    a.base.deref.values.val = [] ∧
    fl.sealed_len.val + fl.tail.val.length ≤ a.base.deref.len.val

private theorem if_eq_ok_svb {P : Prop} [Decidable P] {α : Type _} {t e : Result α} {r : α}
    (h : (if P then t else e) = .ok r) :
    (P ∧ t = .ok r) ∨ (¬ P ∧ e = .ok r) := by
  by_cases hp : P
  · left; simp only [ite_eq_left hp] at h; exact ⟨hp, h⟩
  · right; simp only [ite_eq_right hp] at h; exact ⟨hp, h⟩

private theorem u32_cast_usize_val_svb (u : Std.U32) :
    (UScalar.cast .Usize u).val = u.val := by
  have hu : u.val < 2 ^ 32 := by
    have := u.hBounds
    simpa [UScalarTy.U32_numBits_eq] using this
  have hbits : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h32 | h64
    · simp [UScalarTy.numBits, h32]
    · simp [UScalarTy.numBits, h64]
  simp only [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hu hbits)

private theorem usize_wrapping_sub_val_of_le_svb {a b : Std.Usize} (hle : b.val ≤ a.val) :
    (Std.Usize.wrapping_sub a b).val = a.val - b.val := by
  change (a.bv - b.bv).toNat = a.bv.toNat - b.bv.toNat
  exact BitVec.toNat_sub_of_le hle

private theorem usize_wrapping_add_val_svb (w64 : System.Platform.numBits = 64)
    {a b : Std.Usize} (h : a.val + b.val < 2 ^ 64) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  have h2 : 2 ^ System.Platform.numBits = 2 ^ 64 := by rw [w64]
  have hlt : a.bv.toNat + b.bv.toNat < 2 ^ System.Platform.numBits := by
    rw [h2]; exact h
  change (a.bv + b.bv).toNat = a.bv.toNat + b.bv.toNat
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt hlt

private theorem slice_get_some_lt_svb {T : Type} {s : Slice T} {i : Std.Usize} {v : T}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = .ok (some v)) :
    i.val < s.val.length := by
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq] at h
  have hs := Result.ok_injective h
  by_contra hge
  have hnone : s.val[i.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
  rw [hnone] at hs
  cases hs

private theorem slice_to_vec_u32_val_svb {s : Slice Std.U32} {v : alloc.vec.Vec Std.U32}
    (h : alloc.slice.Slice.to_vec core.clone.CloneU32 s = .ok v) :
    v.val = s.val := by
  have hspec := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s (fun _ _ => rfl)
  rw [h] at hspec
  exact congrArg Slice.val ((WP.spec_ok v).mp hspec).symm

private theorem vec_index_u32_mem_svb {v : alloc.vec.Vec Std.U32} {i : Std.Usize} {x : Std.U32}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i = .ok x) :
    x ∈ v.val := by
  simp only [alloc.vec.Vec.index, core.slice.index.Usize.index,
    Slice.index_usize, Slice.getElem?_Usize_eq] at h
  split at h
  · simp at h
  · rename_i y hget
    cases Result.ok_injective h
    exact List.mem_of_getElem? hget

private theorem vec_push_val_svb {T : Type} {v v' : alloc.vec.Vec T} {x : T}
    (h : alloc.vec.Vec.push v x = .ok v') :
    v'.val = v.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · cases Result.ok_injective h
    simp [alloc.vec.Vec.from_val, List.concat_eq_append]
  · simp at h

private theorem vec_reserve_eq_svb {T A : Type} {v v' : alloc.vec.Vec T} {n : Std.Usize}
    (h : alloc.vec.Vec.reserve A v n = .ok v') :
    v' = v := by
  unfold alloc.vec.Vec.reserve at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
  · exact (Result.ok_injective h).symm
  · simp at h

private theorem vec_truncate_val_svb {T A : Type} {v v' : alloc.vec.Vec T} {n : Std.Usize}
    (h : alloc.vec.Vec.truncate A v n = .ok v') :
    v'.val = v.val.take n.val := by
  simp only [alloc.vec.Vec.truncate] at h
  cases Result.ok_injective h
  simp [alloc.vec.Vec.from_val]

private theorem usize_min_val_svb (a b : Std.Usize) :
    (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
  simp only [core.cmp.impls.OrdUsize.min]
  split
  · rename_i hlt
    exact (Nat.min_eq_right (Nat.le_of_lt hlt)).symm
  · rename_i hnotlt
    exact (Nat.min_eq_left (Nat.le_of_not_lt hnotlt)).symm

private theorem arc_exclusive_mut_spec_svb {T : Type} {a : alloc.sync.Arc T}
    {t : T} {back : T → alloc.sync.Arc T}
    (h : Kernel.verified_exclusive.arc_exclusive_mut a = .ok (t, back)) :
    t = a.deref ∧ ∀ x, (back x).deref = x := by
  unfold Kernel.verified_exclusive.arc_exclusive_mut at h
  rcases bind_eq_ok h with ⟨⟨o, gm_back⟩, hgm, h⟩
  rcases bind_eq_ok h with ⟨⟨t0, ex_back⟩, hex, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
  rcases alloc.sync.Arc.get_mut.law _ _ _ _ hgm with ⟨rfl, _⟩ | ⟨rfl, hback⟩
  · simp [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hex
  · simp only [core.option.Option.expect0Mut1T0, core.option.Option.unwrapMut0T0] at hex
    rcases Prod.mk.inj (Result.ok_injective hex) with ⟨rfl, rfl⟩
    exact ⟨rfl, fun x => by simp only [alloc.sync.Arc.deref, hback]⟩

/-! ## Lookup soundness and arena / environment backing preservation -/

private theorem base_get_packed_some_lt_svb {T : Type _}
    {inst : Kernel.storage.PageRecord T} {b : Kernel.storage.Base T}
    {i : Std.Usize} {v : T}
    (hb : match b.flat with
      | none => b.values.val.length ≤ b.len.val
      | some fl => b.values.val = [] ∧ fl.sealed_len.val + fl.tail.val.length ≤ b.len.val)
    (h : Kernel.storage.Base.get_packed inst b i = .ok (some v)) :
    i.val < b.len.val := by
  unfold Kernel.storage.Base.get_packed at h
  rcases bind_eq_ok h with ⟨o, ho, h⟩
  simp only [core.option.Option.as_ref] at ho
  cases Result.ok_injective ho
  cases hf : b.flat with
  | none =>
    simp only [hf] at h
    cases Result.ok_injective h
  | some fl =>
    simp only [hf] at hb h
    by_cases hge : i ≥ fl.sealed_len
    · rw [ite_eq_left hge] at h
      rcases bind_eq_ok h with ⟨i1, hi1, hget⟩
      simp only [lift] at hi1
      cases Result.ok_injective hi1
      have hsub : (Std.Usize.wrapping_sub i fl.sealed_len).val = i.val - fl.sealed_len.val :=
        usize_wrapping_sub_val_of_le_svb hge
      have hlt : (Std.Usize.wrapping_sub i fl.sealed_len).val < fl.tail.val.length := by
        simpa [alloc.vec.Vec.deref, Slice.from_val] using slice_get_some_lt_svb hget
      omega
    · have hlt : i.val < fl.sealed_len.val := Nat.lt_of_not_le hge
      omega

/-- Under `SessionArenaBackingWF`, every `some` return from `Arena.try_get` bounds `i.val`. -/
theorem arena_try_get_some_lt {T : Type _}
    {inst : Kernel.storage.PageRecord T} {a : Kernel.verified_arena.Arena T}
    {i : Std.Usize} {v : T}
    (hb : SessionArenaBackingWF a)
    (h : Kernel.verified_arena.Arena.try_get inst a i = .ok (some v)) :
    i.val < sessionArenaLen a := by
  unfold Kernel.verified_arena.Arena.try_get at h
  rcases bind_eq_ok h with ⟨b, hb_eq, h⟩
  simp only [lift, alloc.sync.Arc.deref] at hb_eq
  cases Result.ok_injective hb_eq
  unfold Kernel.storage.Base.get_with_tail at h
  rcases bind_eq_ok h with ⟨o, ho, h⟩
  cases o with
  | some v0 =>
    have hlt : i.val < a.base.deref.values.val.length := by
      simpa [alloc.vec.Vec.deref, Slice.from_val, alloc.sync.Arc.deref] using slice_get_some_lt_svb ho
    unfold SessionArenaBackingWF at hb
    unfold sessionArenaLen
    cases hf : a.base.deref.flat with
    | none =>
      simp only [hf] at hb
      omega
    | some fl =>
      simp only [hf] at hb
      simp [hb.1] at hlt
  | none =>
    rcases bind_eq_ok h with ⟨i1, hi1, h⟩
    rcases bind_eq_ok h with ⟨o1, ho1, h⟩
    cases o1 with
    | some v1 =>
      by_cases hltBase : i.val < a.base.deref.len.val
      · unfold sessionArenaLen; omega
      · have hle : a.base.deref.len.val ≤ i.val := Nat.le_of_not_lt hltBase
        simp only [lift] at hi1
        cases Result.ok_injective hi1
        have hsub : (core.num.Usize.wrapping_sub i a.base.deref.len).val =
            i.val - a.base.deref.len.val := by
          unfold core.num.Usize.wrapping_sub
          exact usize_wrapping_sub_val_of_le_svb hle
        have hltTail : (core.num.Usize.wrapping_sub i a.base.deref.len).val < a.tail.val.length := by
          simpa [alloc.vec.Vec.deref, Slice.from_val, alloc.sync.Arc.deref] using slice_get_some_lt_svb ho1
        unfold sessionArenaLen
        omega
    | none =>
      have hltBase : i.val < a.base.deref.len.val := base_get_packed_some_lt_svb hb h
      unfold sessionArenaLen
      omega

/-- Under `SessionArenaBackingWF`, every normal return from `Arena.index` bounds `i.val`. -/
theorem arena_index_ok_lt {T : Type _}
    {inst : Kernel.storage.PageRecord T} {a : Kernel.verified_arena.Arena T}
    {i : Std.Usize} {v : T}
    (hb : SessionArenaBackingWF a)
    (h : Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inst a i = .ok v) :
    i.val < sessionArenaLen a := by
  unfold Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index at h
  unfold Kernel.verified_arena.Arena.get at h
  rcases bind_eq_ok h with ⟨b, hb_eq, h⟩
  rcases bind_eq_ok h with ⟨o, ho, h⟩
  cases o with
  | none =>
    simp [core.option.Option.expect] at h
  | some v0 =>
    have htry : Kernel.verified_arena.Arena.try_get inst a i = .ok (some v0) := by
      unfold Kernel.verified_arena.Arena.try_get
      simp only [hb_eq, Std.bind_ok]
      exact ho
    exact arena_try_get_some_lt hb htry

/-- Under `SessionArenaBackingWF env.name_keys` and equal name-arena lengths, a normal return from
`Environment.name_key` bounds `n.val` (using `System.Platform.numBits_eq` for `UScalar.cast .Usize n`). -/
theorem env_name_key_ok_lt
    {env : Kernel.env.Environment} {n : Std.U32} {nk : Kernel.env.NameKey}
    (heqLen : sessionArenaLen env.name_keys = sessionArenaLen env.names)
    (hb : SessionArenaBackingWF env.name_keys)
    (h : Kernel.env.Environment.name_key env n = .ok nk) :
    n.val < sessionArenaLen env.names := by
  unfold Kernel.env.Environment.name_key at h
  rcases bind_eq_ok h with ⟨i, hi, hix⟩
  simp only [lift] at hi
  cases Result.ok_injective hi
  have hlt := arena_index_ok_lt hb hix
  rw [u32_cast_usize_val_svb, heqLen] at hlt
  exact hlt

/-- Under `SessionArenaBackingWF env.name_keys` and equal name-arena lengths, a normal return from
`parse.views.has_copy_component` bounds `n.val`. -/
theorem parse_views_has_copy_component_ok_lt
    {env : Kernel.env.Environment} {n : Std.U32} {b : Bool}
    (heqLen : sessionArenaLen env.name_keys = sessionArenaLen env.names)
    (hb : SessionArenaBackingWF env.name_keys)
    (h : Kernel.parse.views.has_copy_component env n = .ok b) :
    n.val < sessionArenaLen env.names := by
  unfold Kernel.parse.views.has_copy_component at h
  rw [Kernel.parse.views.has_copy_component_loop.eq_def] at h
  rcases bind_eq_ok h with ⟨nk, hnk, _⟩
  exact env_name_key_ok_lt heqLen hb hnk

/-- Under `SessionArenaBackingWF self.env.names`, a normal `.Ok ()` return from
`declaration.Input.valid_name` bounds `n.val` (using `System.Platform.numBits_eq` for
`UScalar.cast .Usize n`). -/
theorem declaration_valid_name_ok_lt
    {self : Kernel.parse.Input} {n : Std.U32}
    (hb : SessionArenaBackingWF self.env.names)
    (h : Kernel.declaration.Input.valid_name self n = .ok (.Ok ())) :
    n.val < sessionArenaLen self.env.names := by
  unfold Kernel.declaration.Input.valid_name at h
  rcases bind_eq_ok h with ⟨a, ha, h⟩
  unfold Kernel.env.Environment.impl.names at ha
  cases Result.ok_injective ha
  rcases bind_eq_ok h with ⟨i, hi, h⟩
  simp only [lift] at hi
  cases Result.ok_injective hi
  rcases bind_eq_ok h with ⟨o, ho, h⟩
  cases o with
  | none =>
    simp only [core.option.Option.is_none] at h
    rcases bind_eq_ok h with ⟨_, _, h⟩
    cases Result.ok_injective h
  | some v =>
    have hlt := arena_try_get_some_lt hb ho
    rw [u32_cast_usize_val_svb] at hlt
    exact hlt

/-- `Arena.default` satisfies `SessionArenaBackingWF`. -/
theorem arena_default_backing_wf {T : Type _} {a : Kernel.verified_arena.Arena T}
    (h : Kernel.verified_arena.Arena.Insts.CoreDefaultDefault.default T = .ok a) :
    SessionArenaBackingWF a := by
  unfold Kernel.verified_arena.Arena.Insts.CoreDefaultDefault.default at h
  rcases bind_eq_ok h with ⟨b, hb, h⟩
  unfold Kernel.storage.Base.new at hb
  cases Result.ok_injective hb
  rcases bind_eq_ok h with ⟨arc, harc, h⟩
  simp only [lift, alloc.sync.Arc.new] at harc
  cases Result.ok_injective harc
  cases Result.ok_injective h
  simp [SessionArenaBackingWF, alloc.sync.Arc.deref, alloc.vec.Vec.new, alloc.vec.Vec.from_val]

/-- `Arena.push` leaves `.base` unchanged and preserves `SessionArenaBackingWF`. -/
theorem arena_push_backing_wf {T : Type _}
    {a a' : Kernel.verified_arena.Arena T} {v : T}
    (hb : SessionArenaBackingWF a)
    (h : Kernel.verified_arena.Arena.push a v = .ok a') :
    a'.base = a.base ∧ SessionArenaBackingWF a' := by
  unfold Kernel.verified_arena.Arena.push at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  exact ⟨rfl, hb⟩

/-- `Arena.reserve` preserves `SessionArenaBackingWF`. -/
theorem arena_reserve_backing_wf {T : Type _}
    {a a' : Kernel.verified_arena.Arena T} {n : Std.Usize}
    (hb : SessionArenaBackingWF a)
    (h : Kernel.verified_arena.Arena.reserve a n = .ok a') :
    SessionArenaBackingWF a' := by
  unfold Kernel.verified_arena.Arena.reserve at h
  rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h; exact hb
  · rcases bind_eq_ok h with ⟨isEmp, _, h⟩
    rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨b2, _, h⟩
      rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        cases Result.ok_injective h; exact hb
      · rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases bind_eq_ok h with ⟨⟨b3, back⟩, hmut, h⟩
          rcases bind_eq_ok h with ⟨b4, hres, h⟩
          cases Result.ok_injective h
          rcases arc_exclusive_mut_spec_svb hmut with ⟨rfl, hback⟩
          unfold Kernel.storage.Base.reserve at hres
          unfold SessionArenaBackingWF at hb ⊢
          rw [hback b4]
          cases hf : a.base.deref.flat with
          | none =>
            simp only [hf] at hb hres
            rcases bind_eq_ok hres with ⟨v', hv', hres⟩
            cases Result.ok_injective hres
            rw [vec_reserve_eq_svb hv']
            simpa [hf] using hb
          | some fl =>
            simp only [hf] at hb hres
            rcases bind_eq_ok hres with ⟨v', hv', hres⟩
            cases Result.ok_injective hres
            rw [vec_reserve_eq_svb hv']
            simpa [hf] using hb
        · cases Result.ok_injective h; exact hb
    · cases Result.ok_injective h; exact hb

/-- `Arena.freeze` preserves `SessionArenaBackingWF` on both `true` and `false` returns,
assuming `w64` and `sessionArenaLen a < 2 ^ 64` so `Base.append` does not wrap. -/
theorem arena_freeze_backing_wf (w64 : System.Platform.numBits = 64) {T : Type _}
    {a a' : Kernel.verified_arena.Arena T} {b : Bool}
    (hlen : sessionArenaLen a < 2 ^ 64)
    (hb : SessionArenaBackingWF a)
    (h : Kernel.verified_arena.Arena.freeze a = .ok (b, a')) :
    SessionArenaBackingWF a' := by
  unfold Kernel.verified_arena.Arena.freeze at h
  rcases bind_eq_ok h with ⟨isEmp, _, h⟩
  rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hb
  · rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hb
    · rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hb
      · rcases bind_eq_ok h with ⟨⟨base, back⟩, hmut, h⟩
        rcases bind_eq_ok h with ⟨⟨base1, v⟩, happ, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        rcases arc_exclusive_mut_spec_svb hmut with ⟨rfl, hback⟩
        have hlen' : (Std.Usize.wrapping_add a.base.deref.len (alloc.vec.Vec.len a.tail)).val =
            a.base.deref.len.val + a.tail.val.length := by
          apply usize_wrapping_add_val_svb w64
          simpa [sessionArenaLen, alloc.vec.Vec.len] using hlen
        unfold Kernel.storage.Base.append at happ
        unfold SessionArenaBackingWF at hb ⊢
        rw [hback base1]
        cases hf : a.base.deref.flat with
        | none =>
          simp only [hf, lift, Std.bind_ok] at hb happ
          rcases bind_eq_ok happ with ⟨ie, hie, happ⟩
          simp only [alloc.vec.Vec.is_empty] at hie
          cases Result.ok_injective hie
          rcases if_eq_ok_svb happ with ⟨hieT, happ⟩ | ⟨_, happ⟩
          · have hnil : a.base.deref.values.val = [] := List.isEmpty_iff.mp hieT
            rcases bind_eq_ok happ with ⟨_, _, happ⟩
            rcases bind_eq_ok happ with ⟨_, _, happ⟩
            split at happ
            · simp only [core.mem.swap] at happ
              rcases Prod.mk.inj (Result.ok_injective happ) with ⟨rfl, rfl⟩
              change a.tail.val.length ≤ (Std.Usize.wrapping_add a.base.deref.len (alloc.vec.Vec.len a.tail)).val
              omega
            · rcases bind_eq_ok happ with ⟨⟨v1, t1⟩, hva, happ⟩
              rcases Prod.mk.inj (Result.ok_injective happ) with ⟨rfl, rfl⟩
              simp only [alloc.vec.Vec.append] at hva
              split at hva
              · rcases Prod.mk.inj (Result.ok_injective hva) with ⟨rfl, rfl⟩
                dsimp only
                simp only [alloc.vec.Vec.from_val, List.length_append]
                omega
              · simp at hva
          · rcases bind_eq_ok happ with ⟨⟨v1, t1⟩, hva, happ⟩
            rcases Prod.mk.inj (Result.ok_injective happ) with ⟨rfl, rfl⟩
            simp only [alloc.vec.Vec.append] at hva
            split at hva
            · rcases Prod.mk.inj (Result.ok_injective hva) with ⟨rfl, rfl⟩
              dsimp only
              simp only [alloc.vec.Vec.from_val, List.length_append]
              omega
            · simp at hva
        | some fl =>
          simp only [hf, lift, Std.bind_ok] at hb happ
          rcases bind_eq_ok happ with ⟨ie, hie, happ⟩
          simp only [alloc.vec.Vec.is_empty] at hie
          cases Result.ok_injective hie
          rcases if_eq_ok_svb happ with ⟨hieT, happ⟩ | ⟨_, happ⟩
          · have hnil : fl.tail.val = [] := List.isEmpty_iff.mp hieT
            rcases bind_eq_ok happ with ⟨_, _, happ⟩
            rcases bind_eq_ok happ with ⟨_, _, happ⟩
            split at happ
            · simp only [core.mem.swap] at happ
              rcases Prod.mk.inj (Result.ok_injective happ) with ⟨rfl, rfl⟩
              refine ⟨hb.1, ?_⟩
              change fl.sealed_len.val + a.tail.val.length ≤
                (Std.Usize.wrapping_add a.base.deref.len (alloc.vec.Vec.len a.tail)).val
              omega
            · rcases bind_eq_ok happ with ⟨⟨v1, t1⟩, hva, happ⟩
              rcases Prod.mk.inj (Result.ok_injective happ) with ⟨rfl, rfl⟩
              simp only [alloc.vec.Vec.append] at hva
              split at hva
              · rcases Prod.mk.inj (Result.ok_injective hva) with ⟨rfl, rfl⟩
                refine ⟨hb.1, ?_⟩
                dsimp only
                simp only [alloc.vec.Vec.from_val, List.length_append]
                omega
              · simp at hva
          · rcases bind_eq_ok happ with ⟨⟨v1, t1⟩, hva, happ⟩
            rcases Prod.mk.inj (Result.ok_injective happ) with ⟨rfl, rfl⟩
            simp only [alloc.vec.Vec.append] at hva
            split at hva
            · rcases Prod.mk.inj (Result.ok_injective hva) with ⟨rfl, rfl⟩
              refine ⟨hb.1, ?_⟩
              dsimp only
              simp only [alloc.vec.Vec.from_val, List.length_append]
              omega
            · simp at hva

/-- `Arena.truncate` preserves `SessionArenaBackingWF` on both `true` and `false` returns. -/
theorem arena_truncate_backing_wf {T : Type _}
    {a a' : Kernel.verified_arena.Arena T} {n : Std.Usize} {b : Bool}
    (hb : SessionArenaBackingWF a)
    (h : Kernel.verified_arena.Arena.truncate a n = .ok (b, a')) :
    SessionArenaBackingWF a' := by
  unfold Kernel.verified_arena.Arena.truncate at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  split at h
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact hb
  · rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hb
    · rcases bind_eq_ok h with ⟨isEmp, _, h⟩
      rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hb
        · rcases bind_eq_ok h with ⟨⟨base, back⟩, hmut, h⟩
          rcases bind_eq_ok h with ⟨canR, _, h⟩
          rcases arc_exclusive_mut_spec_svb hmut with ⟨rfl, hback⟩
          rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
          · rcases bind_eq_ok h with ⟨base1, htr, h⟩
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            unfold Kernel.storage.Base.truncate at htr
            unfold SessionArenaBackingWF at hb ⊢
            rw [hback base1]
            cases hf : a.base.deref.flat with
            | none =>
              simp only [hf] at hb htr
              rcases bind_eq_ok htr with ⟨v, hv, htr⟩
              rcases bind_eq_ok htr with ⟨i, hi, htr⟩
              simp only [lift] at hi
              cases Result.ok_injective hi
              cases Result.ok_injective htr
              change v.val.length ≤ (core.cmp.impls.OrdUsize.min a.base.deref.len n).val
              rw [vec_truncate_val_svb hv, List.length_take, usize_min_val_svb]
              omega
            | some fl =>
              simp only [hf] at hb htr
              rcases bind_eq_ok htr with ⟨o, ho, htr⟩
              simp only [lift] at ho
              cases Result.ok_injective ho
              rcases bind_eq_ok htr with ⟨d, hd, htr⟩
              rcases bind_eq_ok htr with ⟨v, hv, htr⟩
              rcases bind_eq_ok htr with ⟨i1, hi1, htr⟩
              simp only [lift] at hi1
              cases Result.ok_injective hi1
              cases Result.ok_injective htr
              have hsub : fl.sealed_len.val ≤ n.val ∧ d.val = n.val - fl.sealed_len.val := by
                have hcs := Usize.checked_sub_bv_spec n fl.sealed_len
                cases hco : Usize.checked_sub n fl.sealed_len with
                | none => simp [hco, core.option.Option.expect] at hd
                | some sub0 =>
                  simp only [hco, core.option.Option.expect] at hd
                  have hsubEq : sub0 = d := Result.ok_injective hd
                  subst hsubEq
                  simp only [hco] at hcs
                  omega
              refine ⟨hb.1, ?_⟩
              change fl.sealed_len.val + v.val.length ≤
                (core.cmp.impls.OrdUsize.min a.base.deref.len n).val
              rw [vec_truncate_val_svb hv, List.length_take, usize_min_val_svb]
              omega
          · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            unfold SessionArenaBackingWF at hb ⊢
            rw [hback a.base.deref]
            exact hb
      · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hb

/-- `Arena.fork_leased` leaves `.base` unchanged on both child and parent arenas and preserves
`SessionArenaBackingWF`. -/
theorem arena_fork_leased_backing_wf {T : Type _}
    {a child a' : Kernel.verified_arena.Arena T} {lease : Kernel.verified_arena.ArenaLease}
    (hb : SessionArenaBackingWF a)
    (h : Kernel.verified_arena.Arena.fork_leased a = .ok ((child, lease), a')) :
    child.base = a.base ∧ a'.base = a.base ∧
    SessionArenaBackingWF child ∧ SessionArenaBackingWF a' := by
  unfold Kernel.verified_arena.Arena.fork_leased at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨arc, harc, h⟩
  simp only [lift, alloc.sync.Arc.clone] at harc
  cases Result.ok_injective harc
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨hp, rfl⟩
  rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, hb, hb⟩

/-- `Arena.retire` leaves `.base` unchanged and preserves `SessionArenaBackingWF`. -/
theorem arena_retire_backing_wf {T : Type _}
    {a a' : Kernel.verified_arena.Arena T} {lease : Kernel.verified_arena.ArenaLease}
    (hb : SessionArenaBackingWF a)
    (h : Kernel.verified_arena.Arena.retire a lease = .ok a') :
    a'.base = a.base ∧ SessionArenaBackingWF a' := by
  unfold Kernel.verified_arena.Arena.retire at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  exact ⟨rfl, hb⟩

/-- `Environment.new` establishes `SessionArenaBackingWF` on both `names` and `name_keys`. -/
theorem env_new_arena_backing_wf {e : Kernel.env.Environment}
    (h : Kernel.env.Environment.new = .ok e) :
    SessionArenaBackingWF e.names ∧ SessionArenaBackingWF e.name_keys := by
  unfold Kernel.env.Environment.new at h
  rcases bind_eq_ok h with ⟨e0, he0, h⟩
  unfold Kernel.env.Environment.Insts.CoreDefaultDefault.default at he0
  rcases bind_eq_ok he0 with ⟨_, _, he0⟩
  rcases bind_eq_ok he0 with ⟨a1, ha1, he0⟩
  rcases bind_eq_ok he0 with ⟨_, _, he0⟩
  rcases bind_eq_ok he0 with ⟨a3, ha3, he0⟩
  rcases bind_eq_ok he0 with ⟨_, _, he0⟩
  rcases bind_eq_ok he0 with ⟨_, _, he0⟩
  rcases bind_eq_ok he0 with ⟨_, _, he0⟩
  rcases bind_eq_ok he0 with ⟨_, _, he0⟩
  rcases bind_eq_ok he0 with ⟨_, _, he0⟩
  rcases bind_eq_ok he0 with ⟨_, _, he0⟩
  cases Result.ok_injective he0
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨a1', ha1', h⟩
  rcases bind_eq_ok h with ⟨a3', ha3', h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, back⟩, hnm, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  unfold Kernel.env.Environment.name_map_mut at hnm
  rcases bind_eq_ok hnm with ⟨_, _, hnm⟩
  rcases bind_eq_ok hnm with ⟨⟨_, _⟩, _, hnm⟩
  rcases Prod.mk.inj (Result.ok_injective hnm) with ⟨_, rfl⟩
  exact ⟨(arena_push_backing_wf (arena_default_backing_wf ha1) ha1').2,
         (arena_push_backing_wf (arena_default_backing_wf ha3) ha3').2⟩

/-- `parse.Input.new` establishes `SessionArenaBackingWF` on both `env.names` and `env.name_keys`. -/
theorem parse_input_new_arena_backing_wf
    {threads : core.num.nonzero.NonZero Std.Usize
      core.num.niche_types.NonZeroUsizeInner}
    {self : Kernel.parse.Input}
    (h : Kernel.parse.Input.new threads = .ok self) :
    SessionArenaBackingWF self.env.names ∧ SessionArenaBackingWF self.env.name_keys := by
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
  exact env_new_arena_backing_wf he

/-- `parse.Input.new_root` establishes `SessionArenaBackingWF` on both `env.names` and
`env.name_keys`. -/
theorem parse_input_new_root_arena_backing_wf
    {threads : core.num.nonzero.NonZero Std.Usize
      core.num.niche_types.NonZeroUsizeInner}
    {self : Kernel.parse.Input}
    (h : Kernel.parse.Input.new_root threads = .ok self) :
    SessionArenaBackingWF self.env.names ∧ SessionArenaBackingWF self.env.name_keys := by
  unfold Kernel.parse.Input.new_root at h
  rcases bind_eq_ok h with ⟨s0, hs0, h⟩
  unfold Kernel.parse.Input.into_root at h
  cases Result.ok_injective h
  have h0 := parse_input_new_arena_backing_wf hs0
  exact h0

private theorem env_record_new_name_arena_base_eq_svb
    {e e' : Kernel.env.Environment} {n out : Std.U32} {key : Kernel.env.NameKey}
    {display : alloc.sync.Arc Str} {track : Bool}
    (h : Kernel.env.Environment.record_new_name e n key display track = .ok (out, e')) :
    e'.names.base = e.names.base ∧ e'.name_keys.base = e.name_keys.base := by
  unfold Kernel.env.Environment.record_new_name at h
  rcases bind_eq_ok h with ⟨a, ha, h⟩
  have hka : a.base = e.name_keys.base := by
    unfold Kernel.verified_arena.Arena.push at ha
    rcases bind_eq_ok ha with ⟨_, _, ha⟩
    cases Result.ok_injective ha; rfl
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  cases s with
  | inr p =>
    rcases p with ⟨out0, e0⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
    · cases Result.ok_injective hs
    · rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨b, _, hs⟩
      rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
      · cases Result.ok_injective hs
      · rcases bind_eq_ok hs with ⟨a1, ha1, hs⟩
        rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs)) with ⟨-, rfl⟩
        unfold Kernel.verified_arena.Arena.push at ha1
        rcases bind_eq_ok ha1 with ⟨_, _, ha1⟩
        cases Result.ok_injective ha1
        exact ⟨rfl, hka⟩
  | inl u =>
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨a2, ha2, h⟩
    have hna : a2.base = e.names.base := by
      unfold Kernel.verified_arena.Arena.push at ha2
      rcases bind_eq_ok ha2 with ⟨_, _, ha2⟩
      cases Result.ok_injective ha2; rfl
    rcases bind_eq_ok h with ⟨b, _, h⟩
    rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨b1, _, h⟩
      rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact ⟨hna, hka⟩
      · rcases bind_eq_ok h with ⟨⟨_, back⟩, hnm, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        unfold Kernel.env.Environment.name_map_mut at hnm
        rcases bind_eq_ok hnm with ⟨_, _, hnm⟩
        rcases bind_eq_ok hnm with ⟨⟨_, _⟩, _, hnm⟩
        rcases Prod.mk.inj (Result.ok_injective hnm) with ⟨_, rfl⟩
        exact ⟨hna, hka⟩
    · rcases bind_eq_ok h with ⟨⟨o, back⟩, _, h⟩
      cases o with
      | none =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨b1, _, h⟩
        rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨hna, hka⟩
        · rcases bind_eq_ok h with ⟨⟨_, back1⟩, hnm, h⟩
          rcases bind_eq_ok h with ⟨_, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          unfold Kernel.env.Environment.name_map_mut at hnm
          rcases bind_eq_ok hnm with ⟨_, _, hnm⟩
          rcases bind_eq_ok hnm with ⟨⟨_, _⟩, _, hnm⟩
          rcases Prod.mk.inj (Result.ok_injective hnm) with ⟨_, rfl⟩
          exact ⟨hna, hka⟩
      | some m0 =>
        rcases bind_eq_ok h with ⟨⟨b1, _⟩, _, h⟩
        rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
          rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨hna, hka⟩
        · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact ⟨hna, hka⟩

private theorem env_intern_name_in_arena_base_eq_svb
    {e e' : Kernel.env.Environment} {key : Kernel.env.NameKey}
    {buf buf' : String} {track : Bool} {out : Std.U32}
    (h : Kernel.env.Environment.intern_name_in e key buf track = .ok (out, e', buf')) :
    e'.names.base = e.names.base ∧ e'.name_keys.base = e.name_keys.base := by
  unfold Kernel.env.Environment.intern_name_in at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨entry, _⟩, _, h⟩
  cases entry with
  | Occupied found =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hp⟩
    rcases Prod.mk.inj hp with ⟨rfl, -⟩
    exact ⟨rfl, rfl⟩
  | Vacant ve =>
    rcases bind_eq_ok h with ⟨⟨⟨key1, _⟩, _⟩, _, h⟩
    rcases bind_eq_ok h with ⟨s, hs, h⟩
    cases s with
    | inr t =>
      cases Result.ok_injective h
      cases key1 with
      | Root =>
        rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs)) with ⟨-, hp⟩
        rcases Prod.mk.inj hp with ⟨rfl, -⟩
        exact ⟨rfl, rfl⟩
      | Str _ _ =>
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        cases Result.ok_injective hs
      | Num _ _ =>
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        cases Result.ok_injective hs
    | inl t =>
      rcases t with ⟨buf1, key2, display⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, e1⟩, hrec, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, hp⟩
      rcases Prod.mk.inj hp with ⟨rfl, -⟩
      have hrec' := env_record_new_name_arena_base_eq_svb hrec
      exact hrec'

private theorem env_str_name_in_loop_arena_base_eq_svb
    (part : Str)
    (as_mut_back : Option Kernel.env.CompactNameIntern → Option Kernel.env.CompactNameIntern) :
    ∀ (a : alloc.sync.Arc (Kernel.storage.Map Std.U32 (alloc.sync.Arc Kernel.env.Decl)))
      (a1 : Kernel.verified_arena.Arena (alloc.sync.Arc Str))
      (a2 : alloc.sync.Arc (Kernel.storage.Map (alloc.sync.Arc Str) Std.U32))
      (a3 : Kernel.verified_arena.Arena Kernel.env.NameKey)
      (m : Kernel.storage.Map Kernel.env.NameKey Std.U32)
      (o : Option (alloc.sync.Arc Kernel.env.CheckingCache))
      (ml ml1 : Kernel.env.MapLedger) (i : Std.U64) (i1 : Std.Usize)
      (o1 : Option (alloc.vec.Vec Std.U32)) (pre : Std.U32) (buf : String)
      (track : Bool) (cni : Kernel.env.CompactNameIntern)
      (h : Std.U32) (mask i2 : Std.Usize) (tail : Slice Kernel.env.NameKey)
      (out : Std.U32) (e' : Kernel.env.Environment) (buf' : String),
      Kernel.env.Environment.str_name_in_loop part as_mut_back a a1 a2 a3 m o ml ml1 i i1 o1
        pre buf track cni h mask i2 tail = .ok (out, e', buf') →
      e'.names.base = a1.base ∧ e'.name_keys.base = a3.base := by
  partial_induct Kernel.env.Environment.str_name_in_loop
  intro rec_call ih a a1 a2 a3 m o ml ml1 i i1 o1 pre buf track cni h mask i2 tail
    out e' buf' hstep
  dsimp only at hstep
  rcases bind_eq_ok hstep with ⟨⟨sh, np1⟩, _, hstep⟩
  rcases bind_eq_ok hstep with ⟨s, hs, hstep⟩
  cases s with
  | inl t =>
    cases Result.ok_injective hstep
    rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
    · rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨⟨_, e1⟩, hrec, hs⟩
      rcases Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs)) with ⟨-, hp⟩
      rcases Prod.mk.inj hp with ⟨rfl, -⟩
      exact env_record_new_name_arena_base_eq_svb hrec
    · rcases bind_eq_ok hs with ⟨s1, hs1, hs⟩
      cases s1 with
      | inl _ =>
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        cases Result.ok_injective hs
      | inr t1 =>
        cases Sum.inl.inj (Result.ok_injective hs)
        rcases if_eq_ok_svb hs1 with ⟨_, hs1⟩ | ⟨_, hs1⟩
        · rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
          rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
          rcases bind_eq_ok hs1 with ⟨k, _, hs1⟩
          rcases bind_eq_ok hs1 with ⟨s2, hs2, hs1⟩
          cases s2 with
          | inl _ => cases Result.ok_injective hs1
          | inr t2 =>
            cases Sum.inr.inj (Result.ok_injective hs1)
            cases k with
            | Str kpre kstr =>
              rcases bind_eq_ok hs2 with ⟨s3, hs3, hs2⟩
              cases s3 with
              | inl _ => cases Result.ok_injective hs2
              | inr t3 =>
                cases Sum.inr.inj (Result.ok_injective hs2)
                rcases if_eq_ok_svb hs3 with ⟨_, hs3⟩ | ⟨_, hs3⟩
                · rcases bind_eq_ok hs3 with ⟨_, _, hs3⟩
                  rcases bind_eq_ok hs3 with ⟨b, _, hs3⟩
                  rcases if_eq_ok_svb hs3 with ⟨_, hs3⟩ | ⟨_, hs3⟩
                  · rcases bind_eq_ok hs3 with ⟨_, _, hs3⟩
                    rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs3)) with ⟨-, hp⟩
                    rcases Prod.mk.inj hp with ⟨rfl, -⟩
                    exact ⟨rfl, rfl⟩
                  · cases Result.ok_injective hs3
                · cases Result.ok_injective hs3
            | Root => cases Result.ok_injective hs2
            | Num _ _ => cases Result.ok_injective hs2
        · cases Result.ok_injective hs1
  | inr t =>
    rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
    · rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      cases Result.ok_injective hs
    · rcases bind_eq_ok hs with ⟨s1, _, hs⟩
      cases s1 with
      | inr _ => cases Result.ok_injective hs
      | inl _ =>
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        cases Sum.inr.inj (Result.ok_injective hs)
        exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ out e' buf' hstep

/-- `Environment.str_name` leaves `names.base` and `name_keys.base` unchanged. -/
theorem env_str_name_arena_base_eq
    {e e' : Kernel.env.Environment} {pre out : Std.U32} {part : Str}
    (h : Kernel.env.Environment.str_name e pre part = .ok (out, e')) :
    e'.names.base = e.names.base ∧ e'.name_keys.base = e.name_keys.base := by
  unfold Kernel.env.Environment.str_name at h
  rcases bind_eq_ok h with ⟨buf, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, e1, buf1⟩, hs, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
  unfold Kernel.env.Environment.str_name_in at hs
  rcases bind_eq_ok hs with ⟨⟨o, back⟩, _, hs⟩
  cases o with
  | none =>
    rcases bind_eq_ok hs with ⟨_, _, hs⟩
    have h0 := env_intern_name_in_arena_base_eq_svb hs
    exact h0
  | some compact =>
    rcases bind_eq_ok hs with ⟨_, _, hs⟩
    rcases bind_eq_ok hs with ⟨_, _, hs⟩
    rcases bind_eq_ok hs with ⟨_, _, hs⟩
    rcases bind_eq_ok hs with ⟨_, _, hs⟩
    rcases bind_eq_ok hs with ⟨_, _, hs⟩
    exact env_str_name_in_loop_arena_base_eq_svb part back _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ hs

private theorem env_num_name_in_loop_arena_base_eq_svb
    (as_mut_back : Option Kernel.env.CompactNameIntern → Option Kernel.env.CompactNameIntern) :
    ∀ (a : alloc.sync.Arc (Kernel.storage.Map Std.U32 (alloc.sync.Arc Kernel.env.Decl)))
      (a1 : Kernel.verified_arena.Arena (alloc.sync.Arc Str))
      (a2 : alloc.sync.Arc (Kernel.storage.Map (alloc.sync.Arc Str) Std.U32))
      (a3 : Kernel.verified_arena.Arena Kernel.env.NameKey)
      (m : Kernel.storage.Map Kernel.env.NameKey Std.U32)
      (o : Option (alloc.sync.Arc Kernel.env.CheckingCache))
      (ml ml1 : Kernel.env.MapLedger) (i : Std.U64) (i1 : Std.Usize)
      (o1 : Option (alloc.vec.Vec Std.U32)) (pre : Std.U32)
      (num : num_bigint.biguint.BigUint) (buf : String)
      (track : Bool) (cni : Kernel.env.CompactNameIntern)
      (h : Std.U32) (mask i2 : Std.Usize) (tail : Slice Kernel.env.NameKey)
      (out : Std.U32) (e' : Kernel.env.Environment) (buf' : String),
      Kernel.env.Environment.num_name_in_loop as_mut_back a a1 a2 a3 m o ml ml1 i i1 o1
        pre num buf track cni h mask i2 tail = .ok (out, e', buf') →
      e'.names.base = a1.base ∧ e'.name_keys.base = a3.base := by
  partial_induct Kernel.env.Environment.num_name_in_loop
  intro rec_call ih a a1 a2 a3 m o ml ml1 i i1 o1 pre num buf track cni h mask i2 tail
    out e' buf' hstep
  dsimp only at hstep
  rcases bind_eq_ok hstep with ⟨⟨sh, np1⟩, _, hstep⟩
  rcases bind_eq_ok hstep with ⟨s, hs, hstep⟩
  cases s with
  | inl t =>
    cases Result.ok_injective hstep
    rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
    · rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨⟨_, e1⟩, hrec, hs⟩
      rcases Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs)) with ⟨-, hp⟩
      rcases Prod.mk.inj hp with ⟨rfl, -⟩
      exact env_record_new_name_arena_base_eq_svb hrec
    · rcases bind_eq_ok hs with ⟨s1, hs1, hs⟩
      cases s1 with
      | inl _ =>
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        cases Result.ok_injective hs
      | inr t1 =>
        cases Sum.inl.inj (Result.ok_injective hs)
        rcases if_eq_ok_svb hs1 with ⟨_, hs1⟩ | ⟨_, hs1⟩
        · rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
          rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
          rcases bind_eq_ok hs1 with ⟨k, _, hs1⟩
          rcases bind_eq_ok hs1 with ⟨s2, hs2, hs1⟩
          cases s2 with
          | inl _ => cases Result.ok_injective hs1
          | inr t2 =>
            cases Sum.inr.inj (Result.ok_injective hs1)
            cases k with
            | Num kpre knum =>
              rcases bind_eq_ok hs2 with ⟨s3, hs3, hs2⟩
              cases s3 with
              | inl _ => cases Result.ok_injective hs2
              | inr t3 =>
                cases Sum.inr.inj (Result.ok_injective hs2)
                rcases if_eq_ok_svb hs3 with ⟨_, hs3⟩ | ⟨_, hs3⟩
                · rcases bind_eq_ok hs3 with ⟨b, _, hs3⟩
                  rcases if_eq_ok_svb hs3 with ⟨_, hs3⟩ | ⟨_, hs3⟩
                  · rcases bind_eq_ok hs3 with ⟨_, _, hs3⟩
                    rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs3)) with ⟨-, hp⟩
                    rcases Prod.mk.inj hp with ⟨rfl, -⟩
                    exact ⟨rfl, rfl⟩
                  · cases Result.ok_injective hs3
                · cases Result.ok_injective hs3
            | Root => cases Result.ok_injective hs2
            | Str _ _ => cases Result.ok_injective hs2
        · cases Result.ok_injective hs1
  | inr t =>
    rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
    · rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      rcases bind_eq_ok hs with ⟨_, _, hs⟩
      cases Result.ok_injective hs
    · rcases bind_eq_ok hs with ⟨s1, _, hs⟩
      cases s1 with
      | inr _ => cases Result.ok_injective hs
      | inl _ =>
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        rcases bind_eq_ok hs with ⟨_, _, hs⟩
        cases Sum.inr.inj (Result.ok_injective hs)
        exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ out e' buf' hstep

/-- `Environment.num_name` leaves `names.base` and `name_keys.base` unchanged. -/
theorem env_num_name_arena_base_eq
    {e e' : Kernel.env.Environment} {pre out : Std.U32} {num : num_bigint.biguint.BigUint}
    (h : Kernel.env.Environment.num_name e pre num = .ok (out, e')) :
    e'.names.base = e.names.base ∧ e'.name_keys.base = e.name_keys.base := by
  unfold Kernel.env.Environment.num_name at h
  rcases bind_eq_ok h with ⟨buf, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, e1, buf1⟩, hn, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
  unfold Kernel.env.Environment.num_name_in at hn
  rcases bind_eq_ok hn with ⟨⟨o, back⟩, _, hn⟩
  cases o with
  | none =>
    dsimp only at hn
    have h0 := env_intern_name_in_arena_base_eq_svb hn
    exact h0
  | some compact =>
    rcases bind_eq_ok hn with ⟨_, _, hn⟩
    rcases bind_eq_ok hn with ⟨_, _, hn⟩
    rcases bind_eq_ok hn with ⟨_, _, hn⟩
    rcases bind_eq_ok hn with ⟨_, _, hn⟩
    rcases bind_eq_ok hn with ⟨_, _, hn⟩
    exact env_num_name_in_loop_arena_base_eq_svb back _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ hn

/-- `Environment.begin_transaction` preserves `SessionArenaBackingWF` on both `Ok` and `Err`
arms, assuming `w64` and both name arenas have length `< 2 ^ 64`. -/
theorem env_begin_transaction_arena_backing_wf (w64 : System.Platform.numBits = 64)
    {e e' : Kernel.env.Environment}
    {r : core.result.Result Std.Usize (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    (hlenN : sessionArenaLen e.names < 2 ^ 64)
    (hlenK : sessionArenaLen e.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF e.names)
    (hbK : SessionArenaBackingWF e.name_keys)
    (h : Kernel.env.Environment.begin_transaction e = .ok (r, e')) :
    SessionArenaBackingWF e'.names ∧ SessionArenaBackingWF e'.name_keys := by
  unfold Kernel.env.Environment.begin_transaction at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨b1, _, h⟩
  rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨hbN, hbK⟩
  · rcases bind_eq_ok h with ⟨b2, _, h⟩
    rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨hbN, hbK⟩
    · rcases bind_eq_ok h with ⟨⟨b3, a⟩, ha, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨b4, a1⟩, ha1, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨arena_freeze_backing_wf w64 hlenN hbN ha,
             arena_freeze_backing_wf w64 hlenK hbK ha1⟩

/-- `Environment.commit_transaction` preserves `SessionArenaBackingWF` on both name arenas. -/
theorem env_commit_transaction_arena_backing_wf
    {e e' : Kernel.env.Environment}
    (hbN : SessionArenaBackingWF e.names)
    (hbK : SessionArenaBackingWF e.name_keys)
    (h : Kernel.env.Environment.commit_transaction e = .ok e') :
    SessionArenaBackingWF e'.names ∧ SessionArenaBackingWF e'.name_keys := by
  unfold Kernel.env.Environment.commit_transaction at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  exact ⟨hbN, hbK⟩

/-- `Environment.rollback_transaction` preserves `SessionArenaBackingWF` on both name arenas,
assuming `w64` and both name arenas have length `< 2 ^ 64`. -/
theorem env_rollback_transaction_arena_backing_wf (w64 : System.Platform.numBits = 64)
    {e e' : Kernel.env.Environment} {names : Std.Usize}
    (hlenN : sessionArenaLen e.names < 2 ^ 64)
    (hlenK : sessionArenaLen e.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF e.names)
    (hbK : SessionArenaBackingWF e.name_keys)
    (h : Kernel.env.Environment.rollback_transaction e names = .ok e') :
    SessionArenaBackingWF e'.names ∧ SessionArenaBackingWF e'.name_keys := by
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
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨b2, a⟩, ha, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨b3, a1⟩, ha1, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨b4, a2⟩, ha2, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨b5, a3⟩, ha3, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  exact ⟨arena_truncate_backing_wf (arena_freeze_backing_wf w64 hlenN hbN ha) ha2,
         arena_truncate_backing_wf (arena_freeze_backing_wf w64 hlenK hbK ha1) ha3⟩

/-- `Environment.reserve_for_export` preserves `SessionArenaBackingWF` on both name arenas. -/
theorem env_reserve_for_export_arena_backing_wf
    {e e' : Kernel.env.Environment} {nodes : Std.Usize} {track : Bool}
    (hbN : SessionArenaBackingWF e.names)
    (hbK : SessionArenaBackingWF e.name_keys)
    (h : Kernel.env.Environment.reserve_for_export e nodes track = .ok e') :
    SessionArenaBackingWF e'.names ∧ SessionArenaBackingWF e'.name_keys := by
  unfold Kernel.env.Environment.reserve_for_export at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h; exact ⟨hbN, hbK⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h; exact ⟨hbN, hbK⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨a, ha, h⟩
      rcases bind_eq_ok h with ⟨a1, ha1, h⟩
      have hbN' := arena_reserve_backing_wf hbN ha
      have hbK' := arena_reserve_backing_wf hbK ha1
      rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, back1⟩, hnm, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, back2⟩, hdm, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        cases Result.ok_injective h
        unfold Kernel.env.Environment.name_map_mut at hnm
        rcases bind_eq_ok hnm with ⟨_, _, hnm⟩
        rcases bind_eq_ok hnm with ⟨⟨_, _⟩, _, hnm⟩
        rcases Prod.mk.inj (Result.ok_injective hnm) with ⟨_, rfl⟩
        unfold Kernel.env.Environment.decls_mut at hdm
        rcases bind_eq_ok hdm with ⟨_, _, hdm⟩
        rcases bind_eq_ok hdm with ⟨⟨_, _⟩, _, hdm⟩
        rcases Prod.mk.inj (Result.ok_injective hdm) with ⟨_, rfl⟩
        exact ⟨hbN', hbK'⟩
      · rcases bind_eq_ok h with ⟨e1, he1, h⟩
        rcases bind_eq_ok h with ⟨⟨_, back2⟩, hdm, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        cases Result.ok_injective h
        unfold Kernel.env.Environment.decls_mut at hdm
        rcases bind_eq_ok hdm with ⟨_, _, hdm⟩
        rcases bind_eq_ok hdm with ⟨⟨_, _⟩, _, hdm⟩
        rcases Prod.mk.inj (Result.ok_injective hdm) with ⟨_, rfl⟩
        have hnamesEq : e1.names = a ∧ e1.name_keys = a1 := by
          unfold Kernel.env.Environment.enable_compact_name_intern at he1
          rcases bind_eq_ok he1 with ⟨_, _, he1⟩
          rcases if_eq_ok_svb he1 with ⟨_, he1⟩ | ⟨_, he1⟩
          · rcases bind_eq_ok he1 with ⟨_, _, he1⟩
            rcases bind_eq_ok he1 with ⟨_, _, he1⟩
            rcases if_eq_ok_svb he1 with ⟨_, he1⟩ | ⟨_, he1⟩
            · rcases if_eq_ok_svb he1 with ⟨_, he1⟩ | ⟨_, he1⟩
              · rcases bind_eq_ok he1 with ⟨_, _, he1⟩
                rcases bind_eq_ok he1 with ⟨_, _, he1⟩
                cases Result.ok_injective he1; exact ⟨rfl, rfl⟩
              · cases Result.ok_injective he1; exact ⟨rfl, rfl⟩
            · cases Result.ok_injective he1; exact ⟨rfl, rfl⟩
          · cases Result.ok_injective he1; exact ⟨rfl, rfl⟩
        rw [hnamesEq.1, hnamesEq.2]
        exact ⟨hbN', hbK'⟩

private theorem budget_visit_arena_backing_wf_svb {T : Type _}
    {budget budget' : Kernel.parse.pages.Budget} {a a' : Kernel.verified_arena.Arena T}
    (hb : SessionArenaBackingWF a)
    (h : Kernel.parse.pages.Budget.visit
      (Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache T) budget a =
      .ok (budget', a')) :
    SessionArenaBackingWF a' := by
  unfold Kernel.parse.pages.Budget.visit at h
  rcases bind_eq_ok h with ⟨⟨o, back⟩, hpm, h⟩
  have hback : ∀ o1, SessionArenaBackingWF (back o1) := by
    intro o1
    unfold Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache at hpm
    dsimp only at hpm
    unfold Kernel.verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut at hpm
    rcases bind_eq_ok hpm with ⟨⟨o0, pm_back⟩, hpm0, hpm⟩
    rcases Prod.mk.inj (Result.ok_injective hpm) with ⟨-, rfl⟩
    unfold Kernel.alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut at hpm0
    rcases bind_eq_ok hpm0 with ⟨⟨og, gm_back⟩, hgm, hpm0⟩
    rcases alloc.sync.Arc.get_mut.law _ _ _ _ hgm with ⟨rfl, hgmBack⟩ | ⟨rfl, hgmBack⟩
    · rcases Prod.mk.inj (Result.ok_injective hpm0) with ⟨-, rfl⟩
      dsimp only
      rw [hgmBack]
      exact hb
    · rcases bind_eq_ok hpm0 with ⟨⟨_, pm1_back⟩, hpm1, hpm0⟩
      rcases Prod.mk.inj (Result.ok_injective hpm0) with ⟨-, rfl⟩
      dsimp only
      unfold Kernel.storage.Base.Insts.Leap_kernelStoragePageCache at hpm1
      dsimp only at hpm1
      unfold Kernel.storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut at hpm1
      unfold SessionArenaBackingWF at hb ⊢
      simp only [alloc.sync.Arc.deref, hgmBack] at hb ⊢
      cases hf : a.base.flat with
      | none =>
        simp only [hf] at hb hpm1
        rcases Prod.mk.inj (Result.ok_injective hpm1) with ⟨-, rfl⟩
        simpa [hf] using hb
      | some fl =>
        simp only [hf] at hb hpm1
        rcases bind_eq_ok hpm1 with ⟨⟨_, _⟩, _, hpm1⟩
        rcases Prod.mk.inj (Result.ok_injective hpm1) with ⟨-, rfl⟩
        exact hb
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  have hcache : (∀ c, s = .inl c → SessionArenaBackingWF c) ∧
      (∀ b1 c, s = .inr (b1, c) → SessionArenaBackingWF c) := by
    cases o with
    | none =>
      cases Result.ok_injective hs
      exact ⟨fun _ hc => (by cases hc; exact hback none), fun _ _ hc => (by cases hc)⟩
    | some pages =>
      rcases bind_eq_ok hs with ⟨sh, _, hs⟩
      rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
      · cases Result.ok_injective hs
        exact ⟨fun _ hc => (by cases hc; exact hback (some pages)), fun _ _ hc => (by cases hc)⟩
      · rcases bind_eq_ok hs with ⟨_, _, hs⟩
        cases hkeep : budget.keep with
        | none =>
          simp only [hkeep] at hs
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          cases Result.ok_injective hs
          exact ⟨fun _ hc => (by cases hc), fun _ _ hc => (by cases hc; exact hback (some pages))⟩
        | some keep =>
          simp only [hkeep] at hs
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          rcases bind_eq_ok hs with ⟨_, _, hs⟩
          rcases bind_eq_ok hs with ⟨pages1, _, hs⟩
          cases Result.ok_injective hs
          exact ⟨fun _ hc => (by cases hc), fun _ _ hc => (by cases hc; exact hback (some pages1))⟩
  cases s with
  | inr p =>
    rcases p with ⟨b1, c1⟩
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact hcache.2 b1 c1 rfl
  | inl c =>
    have hc := hcache.1 c rfl
    rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨o1, _, h⟩
      cases o1 with
      | none =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hc
      | some _ =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hc
    · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩; exact hc

/-- `Environment.trim_pass` preserves `SessionArenaBackingWF` on both name arenas. -/
theorem env_trim_pass_arena_backing_wf
    {e e' : Kernel.env.Environment} {budget budget' : Kernel.parse.pages.Budget}
    (hbN : SessionArenaBackingWF e.names)
    (hbK : SessionArenaBackingWF e.name_keys)
    (h : Kernel.env.Environment.trim_pass e budget = .ok (e', budget')) :
    SessionArenaBackingWF e'.names ∧ SessionArenaBackingWF e'.name_keys := by
  unfold Kernel.env.Environment.trim_pass at h
  rcases bind_eq_ok h with ⟨⟨_, a⟩, ha, h⟩
  rcases bind_eq_ok h with ⟨⟨_, a1⟩, ha1, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, -⟩
  exact ⟨budget_visit_arena_backing_wf_svb hbN ha,
         budget_visit_arena_backing_wf_svb hbK ha1⟩

/-! ## Private helpers for `SessionCoreWF` and name-creation steps -/

private theorem session_core_wf_of_fields_svb
    {self self' : Kernel.parse.Input}
    (hcore : SessionCoreWF self)
    (hv : self'.views = self.views) (he : self'.env = self.env)
    (hcl : self'.clique = self.clique) (hn : self'.names = self.names) :
    SessionCoreWF self' := by
  rcases hcore with ⟨hN, hK, hEq, hPos, hCl, hIm, hLoc, hNi, hCni⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he]; exact hN
  · rw [he]; exact hK
  · rw [he]; exact hEq
  · rw [he]; exact hPos
  · unfold SessionCliqueBoundsInv at hCl ⊢
    rw [hcl, he]; exact hCl
  · rw [hn, he]; exact hIm
  · rw [hv, he]; exact hLoc
  · rw [he]; exact hNi
  · rw [he]; exact hCni

private theorem session_core_wf_with_env_svb
    {self : Kernel.parse.Input} {e : Kernel.env.Environment}
    (hcore : SessionCoreWF self)
    (hgrow : sessionArenaLen self.env.names ≤ sessionArenaLen e.names)
    (heqLen : sessionArenaLen e.name_keys = sessionArenaLen e.names)
    (hN' : SessionArenaWF Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e.names)
    (hK' : SessionArenaWF Kernel.env.NameKey.Insts.Leap_kernelStoragePageRecord e.name_keys)
    (hni' : SessionMapValuesBounded e.name_intern (sessionArenaLen e.names))
    (hcni' : OptionCompactNameInternWF e.compact_name_intern (sessionArenaLen e.names)) :
    SessionCoreWF { self with env := e } := by
  rcases hcore with ⟨_, _, _, hPos, hCl, hIm, hLoc, _, _⟩
  refine ⟨hN', hK', heqLen, Nat.lt_of_lt_of_le hPos hgrow, ?_, ?_, ?_, hni', hcni'⟩
  · unfold SessionCliqueBoundsInv at hCl ⊢
    cases hc : self.clique with
    | none => trivial
    | some cl =>
      simp only [hc] at hCl
      exact ⟨hCl.1, fun x hx => Nat.lt_of_lt_of_le (hCl.2 x hx) hgrow⟩
  · exact ⟨Nat.le_trans hIm.1 hgrow,
           fun x hx => Nat.lt_of_lt_of_le (hIm.2.1 x hx) hgrow,
           fun p hp => Nat.lt_of_lt_of_le (hIm.2.2 p hp) hgrow⟩
  · exact ⟨fun p hp => Nat.lt_of_lt_of_le (hLoc.1 p hp) hgrow, hLoc.2⟩

private theorem parse_input_str_name_step_svb (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {pre out : Std.U32} {part : Str}
    {e : Kernel.env.Environment} {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hstr : Kernel.env.Environment.str_name self.env pre part = .ok (out, e)) :
    let self' : Kernel.parse.Input := { self with env := e }
    SessionCoreWF self' ∧
    self'.env.names.base = self.env.names.base ∧
    self'.env.name_keys.base = self.env.name_keys.base ∧
    SessionViewsCopiesInv self' bounds ∧
    SessionNameInternFrames self'.env.name_intern niBounds ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    out.val < sessionArenaLen self'.env.names := by
  rcases env_str_name_session_wf w64 hcore.1 hcore.2.1 hcore.2.2.1 hcore.2.2.2.1
    hcore.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2 hstr with
    ⟨hout, hgrow, heqLen, hN', hK', hni', hcni', hwr⟩
  rcases env_str_name_arena_base_eq hstr with ⟨hbN, hbK⟩
  rcases env_str_name_name_intern_frames hf hstr with ⟨hf', hnone', _⟩
  have hcore' := session_core_wf_with_env_svb hcore hgrow heqLen hN' hK' hni' hcni'
  have hinv' := session_views_copies_inv_mono (self := self) (self' := { self with env := e }) rfl rfl rfl hgrow hinv
  exact ⟨hcore', hbN, hbK, hinv', hf', hnone', hwr, hgrow, hout⟩

private theorem parse_input_num_name_step_svb (w64 : System.Platform.numBits = 64)
    {self : Kernel.parse.Input} {pre out : Std.U32} {num : num_bigint.biguint.BigUint}
    {e : Kernel.env.Environment} {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hnum : Kernel.env.Environment.num_name self.env pre num = .ok (out, e)) :
    let self' : Kernel.parse.Input := { self with env := e }
    SessionCoreWF self' ∧
    self'.env.names.base = self.env.names.base ∧
    self'.env.name_keys.base = self.env.name_keys.base ∧
    SessionViewsCopiesInv self' bounds ∧
    SessionNameInternFrames self'.env.name_intern niBounds ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    out.val < sessionArenaLen self'.env.names := by
  rcases env_num_name_session_wf w64 hcore.1 hcore.2.1 hcore.2.2.1 hcore.2.2.2.1
    hcore.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2 hnum with
    ⟨hout, hgrow, heqLen, hN', hK', hni', hcni', hwr⟩
  rcases env_num_name_arena_base_eq hnum with ⟨hbN, hbK⟩
  rcases env_num_name_name_intern_frames hf hnum with ⟨hf', hnone', _⟩
  have hcore' := session_core_wf_with_env_svb hcore hgrow heqLen hN' hK' hni' hcni'
  have hinv' := session_views_copies_inv_mono (self := self) (self' := { self with env := e }) rfl rfl rfl hgrow hinv
  exact ⟨hcore', hbN, hbK, hinv', hf', hnone', hwr, hgrow, hout⟩

/-! ## `relocate_minted_prefix`, `minted_prefix`, `view_declaration_name`, and direct callers -/

private theorem parse_views_relocate_minted_prefix_inv_aux (w64 : System.Platform.numBits = 64)
    {bounds niBounds : List Nat} (self : Kernel.parse.Input) :
    ∀ (n : Std.U32) (opt : Option Std.U32) (self' : Kernel.parse.Input),
      SessionCoreWF self →
      SessionViewsCopiesInv self bounds →
      SessionNameInternFrames self.env.name_intern niBounds →
      Kernel.parse.views.Input.relocate_minted_prefix self n = .ok (opt, self') →
      SessionCoreWF self' ∧
      self'.env.names.base = self.env.names.base ∧
      self'.env.name_keys.base = self.env.name_keys.base ∧
      SessionViewsCopiesInv self' bounds ∧
      SessionNameInternFrames self'.env.name_intern niBounds ∧
      (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
      self'.views = self.views ∧
      self'.clique = self.clique ∧
      self'.env.written = self.env.written ∧
      sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
      (∀ c, opt = some c → c.val < sessionArenaLen self'.env.names) := by
  partial_induct Kernel.parse.views.Input.relocate_minted_prefix
  intro rec_call ih n opt self' hcore hinv hf hstep
  dsimp only at hstep
  rcases bind_eq_ok hstep with ⟨nk, _, hstep⟩
  rcases bind_eq_ok hstep with ⟨nk1, _, hstep⟩
  cases nk1 with
  | Root =>
    rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, rfl⟩
    exact ⟨hcore, rfl, rfl, hinv, hf, id, rfl, rfl, rfl, Nat.le_refl _,
      fun _ hc => by cases hc⟩
  | Str pre s =>
    rcases bind_eq_ok hstep with ⟨o, _, hstep⟩
    rcases bind_eq_ok hstep with ⟨s1, hs1, hstep⟩
    cases s1 with
    | inr p =>
      rcases p with ⟨opt0, self0⟩
      rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, rfl⟩
      cases o with
      | none => cases Result.ok_injective hs1
      | some copy =>
        rcases bind_eq_ok hs1 with ⟨b, _, hs1⟩
        rcases if_eq_ok_svb hs1 with ⟨_, hs1⟩ | ⟨_, hs1⟩
        · rcases bind_eq_ok hs1 with ⟨s2, _, hs1⟩
          rcases bind_eq_ok hs1 with ⟨⟨i, e⟩, hstr, hs1⟩
          rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1)) with ⟨rfl, rfl⟩
          rcases parse_input_str_name_step_svb w64 hcore hinv hf hstr with
            ⟨hcore', hbN, hbK, hinv', hf', hnone', hwr, hgrow, hout⟩
          exact ⟨hcore', hbN, hbK, hinv', hf', hnone', rfl, rfl, hwr, hgrow,
            fun c hc => by cases hc; exact hout⟩
        · cases Result.ok_injective hs1
    | inl _ =>
      rcases bind_eq_ok hstep with ⟨⟨o1, self1⟩, hrec, hstep⟩
      rcases ih pre o1 self1 hcore hinv hf hrec with
        ⟨hcore1, hbN1, hbK1, hinv1, hf1, hnone1, hv1, hcl1, hwr1, hgrow1, _⟩
      cases o1 with
      | none =>
        rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, rfl⟩
        exact ⟨hcore1, hbN1, hbK1, hinv1, hf1, hnone1, hv1, hcl1, hwr1, hgrow1,
          fun _ hc => by cases hc⟩
      | some val =>
        rcases bind_eq_ok hstep with ⟨s2, _, hstep⟩
        rcases bind_eq_ok hstep with ⟨⟨i, e⟩, hstr, hstep⟩
        rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, rfl⟩
        rcases parse_input_str_name_step_svb w64 hcore1 hinv1 hf1 hstr with
          ⟨hcore2, hbN2, hbK2, hinv2, hf2, hnone2, hwr2, hgrow2, hout2⟩
        exact ⟨hcore2, hbN2.trans hbN1, hbK2.trans hbK1, hinv2, hf2,
          fun hn => hnone2 (hnone1 hn), hv1, hcl1, hwr2.trans hwr1,
          Nat.le_trans hgrow1 hgrow2, fun c hc => by cases hc; exact hout2⟩
  | Num pre i =>
    rcases bind_eq_ok hstep with ⟨o, _, hstep⟩
    rcases bind_eq_ok hstep with ⟨s1, hs1, hstep⟩
    cases s1 with
    | inr p =>
      rcases p with ⟨opt0, self0⟩
      rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, rfl⟩
      cases o with
      | none => cases Result.ok_injective hs1
      | some copy =>
        rcases bind_eq_ok hs1 with ⟨b, _, hs1⟩
        rcases if_eq_ok_svb hs1 with ⟨_, hs1⟩ | ⟨_, hs1⟩
        · rcases bind_eq_ok hs1 with ⟨⟨i1, e⟩, hnum, hs1⟩
          rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1)) with ⟨rfl, rfl⟩
          rcases parse_input_num_name_step_svb w64 hcore hinv hf hnum with
            ⟨hcore', hbN, hbK, hinv', hf', hnone', hwr, hgrow, hout⟩
          exact ⟨hcore', hbN, hbK, hinv', hf', hnone', rfl, rfl, hwr, hgrow,
            fun c hc => by cases hc; exact hout⟩
        · cases Result.ok_injective hs1
    | inl _ =>
      rcases bind_eq_ok hstep with ⟨⟨o1, self1⟩, hrec, hstep⟩
      rcases ih pre o1 self1 hcore hinv hf hrec with
        ⟨hcore1, hbN1, hbK1, hinv1, hf1, hnone1, hv1, hcl1, hwr1, hgrow1, _⟩
      cases o1 with
      | none =>
        rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, rfl⟩
        exact ⟨hcore1, hbN1, hbK1, hinv1, hf1, hnone1, hv1, hcl1, hwr1, hgrow1,
          fun _ hc => by cases hc⟩
      | some val =>
        rcases bind_eq_ok hstep with ⟨⟨i1, e⟩, hnum, hstep⟩
        rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, rfl⟩
        rcases parse_input_num_name_step_svb w64 hcore1 hinv1 hf1 hnum with
          ⟨hcore2, hbN2, hbK2, hinv2, hf2, hnone2, hwr2, hgrow2, hout2⟩
        exact ⟨hcore2, hbN2.trans hbN1, hbK2.trans hbK1, hinv2, hf2,
          fun hn => hnone2 (hnone1 hn), hv1, hcl1, hwr2.trans hwr1,
          Nat.le_trans hgrow1 hgrow2, fun c hc => by cases hc; exact hout2⟩

/-- `parse.views.Input.relocate_minted_prefix` preserves all session invariants and both arena
bases for arbitrary `n`, leaving `views` unchanged and bounding any returned `some c`. -/
theorem parse_views_relocate_minted_prefix_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {n : Std.U32} {opt : Option Std.U32}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (h : Kernel.parse.views.Input.relocate_minted_prefix self n = .ok (opt, self')) :
    SessionCoreWF self' ∧
    self'.env.names.base = self.env.names.base ∧
    self'.env.name_keys.base = self.env.name_keys.base ∧
    SessionViewsCopiesInv self' bounds ∧
    SessionNameInternFrames self'.env.name_intern niBounds ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.views = self.views ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    (∀ c, opt = some c → c.val < sessionArenaLen self'.env.names) :=
  parse_views_relocate_minted_prefix_inv_aux w64 self n opt self' hcore hinv hf h

/-- `parse.views.Input.minted_prefix` preserves all session invariants and both arena bases for
arbitrary `n`, leaving `views` unchanged and bounding any returned `some c`. -/
theorem parse_views_minted_prefix_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {n : Std.U32} {opt : Option Std.U32}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (h : Kernel.parse.views.Input.minted_prefix self n = .ok (opt, self')) :
    SessionCoreWF self' ∧
    self'.env.names.base = self.env.names.base ∧
    self'.env.name_keys.base = self.env.name_keys.base ∧
    SessionViewsCopiesInv self' bounds ∧
    SessionNameInternFrames self'.env.name_intern niBounds ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.views = self.views ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    (∀ c, opt = some c → c.val < sessionArenaLen self'.env.names) := by
  unfold Kernel.parse.views.Input.minted_prefix at h
  rcases bind_eq_ok h with ⟨len, _, h⟩
  rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨hcore, rfl, rfl, hinv, hf, id, rfl, rfl, rfl, Nat.le_refl _,
      fun _ hc => by cases hc⟩
  · exact parse_views_relocate_minted_prefix_inv w64 hcore hinv hf h

private theorem parse_views_view_declaration_name_loop_inv_svb (w64 : System.Platform.numBits = 64)
    {bounds niBounds : List Nat} (marker : Std.U32) :
    ∀ (self : Kernel.parse.Input) (k : Std.U32)
      (self' : Kernel.parse.Input) (copy : Std.U32),
      SessionCoreWF self →
      SessionViewsCopiesInv self bounds →
      SessionNameInternFrames self.env.name_intern niBounds →
      Kernel.parse.views.Input.view_declaration_name_loop self marker k = .ok (self', copy) →
      SessionCoreWF self' ∧
      self'.env.names.base = self.env.names.base ∧
      self'.env.name_keys.base = self.env.name_keys.base ∧
      SessionViewsCopiesInv self' bounds ∧
      SessionNameInternFrames self'.env.name_intern niBounds ∧
      (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
      self'.views = self.views ∧
      self'.clique = self.clique ∧
      self'.env.written = self.env.written ∧
      sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
      copy.val < sessionArenaLen self'.env.names := by
  partial_induct Kernel.parse.views.Input.view_declaration_name_loop
  intro rec_call ih self k self' copy hcore hinv hf hstep
  dsimp only at hstep
  rcases bind_eq_ok hstep with ⟨bu, _, hstep⟩
  rcases bind_eq_ok hstep with ⟨⟨c0, e⟩, hnum, hstep⟩
  rcases parse_input_num_name_step_svb w64 hcore hinv hf hnum with
    ⟨hcore1, hbN1, hbK1, hinv1, hf1, hnone1, hwr1, hgrow1, hc0⟩
  rcases bind_eq_ok hstep with ⟨b, _, hstep⟩
  rcases bind_eq_ok hstep with ⟨s, hs, hstep⟩
  cases s with
  | inr p =>
    rcases p with ⟨self0, copy0⟩
    rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, rfl⟩
    rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
    · cases Result.ok_injective hs
    · rcases bind_eq_ok hs with ⟨b1, _, hs⟩
      rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
      · cases Result.ok_injective hs
      · rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs)) with ⟨rfl, rfl⟩
        exact ⟨hcore1, hbN1, hbK1, hinv1, hf1, hnone1, rfl, rfl, hwr1, hgrow1, hc0⟩
  | inl mv =>
    have hmv : mv = self.views := by
      rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
      · exact (Sum.inl.inj (Result.ok_injective hs)).symm
      · rcases bind_eq_ok hs with ⟨b1, _, hs⟩
        rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
        · exact (Sum.inl.inj (Result.ok_injective hs)).symm
        · cases Result.ok_injective hs
    subst hmv
    rcases bind_eq_ok hstep with ⟨k1, _, hstep⟩
    rcases ih { self with env := e } k1 self' copy hcore1 hinv1 hf1 hstep with
      ⟨hcore2, hbN2, hbK2, hinv2, hf2, hnone2, hv2, hcl2, hwr2, hgrow2, hcopy⟩
    exact ⟨hcore2, hbN2.trans hbN1, hbK2.trans hbK1, hinv2, hf2,
      fun hn => hnone2 (hnone1 hn), hv2, hcl2, hwr2.trans hwr1,
      Nat.le_trans hgrow1 hgrow2, hcopy⟩

private theorem parse_views_mint_commit_svb
    {self self' : Kernel.parse.Input} {n copy : Std.U32}
    {m m1 : Kernel.storage.Map Std.U32 Std.U32} {gen : Std.U64}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hn : n.val < sessionArenaLen self.env.names)
    (hcopy : copy.val < sessionArenaLen self.env.names)
    (hinsM : Kernel.storage.Map.insert Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
      Kernel.U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord
      self.views.minted copy n = .ok m)
    (hinsL : Kernel.storage.Map.insert Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
      Kernel.U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord
      self.views.local n copy = .ok m1)
    (hrc : Kernel.parse.views.Input.refresh_context
      { self with views := { self.views with «local» := m1, minted := m, generation := gen } }
      false = .ok self') :
    SessionCoreWF self' ∧
    self'.env = self.env ∧
    SessionViewsCopiesInv self' bounds ∧
    SessionNameInternFrames self'.env.name_intern niBounds ∧
    self'.views.copies = self.views.copies ∧
    self'.views.copy_of = self.views.copy_of ∧
    self'.clique = self.clique := by
  rcases parse_views_refresh_context_views_env_eq hrc with ⟨hv, he, hcl, hnames⟩
  have hmB' : SessionMapValuesBounded m (sessionArenaLen self.env.names) := by
    have hpb := storage_map_insert_pred_bounded (P := fun d b => d.val < b)
      lawfulEq_u32 ⟨hinv.2.2.2.2.2, hinv.2.2.2.2.1⟩ hn hinsM
    exact ⟨hpb.2, hpb.1⟩
  have hlB' : SessionMapValuesBounded m1 (sessionArenaLen self.env.names) := by
    have hpb := storage_map_insert_pred_bounded (P := fun d b => d.val < b)
      lawfulEq_u32 ⟨hcore.2.2.2.2.2.2.1.2, hcore.2.2.2.2.2.2.1.1⟩ hcopy hinsL
    exact ⟨hpb.2, hpb.1⟩
  have hcoreMid : SessionCoreWF
      { self with views := { self.views with «local» := m1, minted := m, generation := gen } } :=
    ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1,
     hcore.2.2.2.2.2.1, hlB', hcore.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2⟩
  have hcore' := session_core_wf_of_fields_svb hcoreMid hv he hcl hnames
  have hinv' : SessionViewsCopiesInv self' bounds := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hv, he]; exact hinv.1
    · rw [hv]; exact hinv.2.1
    · rw [hv, he]; exact hinv.2.2.1
    · rw [hv]; exact hinv.2.2.2.1
    · rw [hv, he]; exact hmB'
  have hcop : self'.views.copies = self.views.copies := by rw [hv]
  have hco : self'.views.copy_of = self.views.copy_of := by rw [hv]
  refine ⟨hcore', he, hinv', ?_, hcop, hco, hcl⟩
  rw [he]; exact hf

private theorem parse_views_view_declaration_name_core_svb (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {n out : Std.U32} {protect : Bool}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hccBound : ∀ b, Kernel.parse.views.has_copy_component self.env n = .ok b →
      n.val < sessionArenaLen self.env.names)
    (h : Kernel.parse.views.Input.view_declaration_name self n protect = .ok (out, self')) :
    SessionCoreWF self' ∧
    self'.env.names.base = self.env.names.base ∧
    self'.env.name_keys.base = self.env.name_keys.base ∧
    SessionViewsCopiesInv self' bounds ∧
    SessionNameInternFrames self'.env.name_intern niBounds ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.views.copies = self.views.copies ∧
    self'.views.copy_of = self.views.copy_of ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    (out = n ∨ out.val < sessionArenaLen self'.env.names) := by
  unfold Kernel.parse.views.Input.view_declaration_name at h
  rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
    exact ⟨hcore, rfl, rfl, hinv, hf, id, rfl, rfl, rfl, rfl, Nat.le_refl _, .inl rfl⟩
  · rcases bind_eq_ok h with ⟨o, ho, h⟩
    cases o with
    | some c =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      have hmem := storage_map_get_flat_none_mem lawfulEq_u32 hcore.2.2.2.2.2.2.1.2 ho
      have hc : c.val < sessionArenaLen self.env.names :=
        hcore.2.2.2.2.2.2.1.1 (n, c) hmem
      exact ⟨hcore, rfl, rfl, hinv, hf, id, rfl, rfl, rfl, rfl, Nat.le_refl _, .inr hc⟩
    | none =>
      rcases bind_eq_ok h with ⟨b1, _, h⟩
      rcases bind_eq_ok h with ⟨s, hs, h⟩
      cases s with
      | inr p =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
        rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
        · rcases bind_eq_ok hs with ⟨b2, _, hs⟩
          rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
          · rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs)) with ⟨rfl, rfl⟩
            exact ⟨hcore, rfl, rfl, hinv, hf, id, rfl, rfl, rfl, rfl, Nat.le_refl _, .inl rfl⟩
          · cases Result.ok_injective hs
        · cases Result.ok_injective hs
      | inl _ =>
        rcases bind_eq_ok h with ⟨b2, hb2, h⟩
        have hn0 : n.val < sessionArenaLen self.env.names := hccBound b2 hb2
        rcases bind_eq_ok h with ⟨pRel, hrel, h⟩
        rcases pRel with ⟨self1, relocated⟩
        have hstep1 :
            SessionCoreWF self1 ∧
            self1.env.names.base = self.env.names.base ∧
            self1.env.name_keys.base = self.env.name_keys.base ∧
            SessionViewsCopiesInv self1 bounds ∧
            SessionNameInternFrames self1.env.name_intern niBounds ∧
            (self.env.compact_name_intern = none → self1.env.compact_name_intern = none) ∧
            self1.views = self.views ∧
            self1.clique = self.clique ∧
            self1.env.written = self.env.written ∧
            sessionArenaLen self.env.names ≤ sessionArenaLen self1.env.names ∧
            (∀ c, relocated = some c → c.val < sessionArenaLen self1.env.names) := by
          rcases if_eq_ok_svb hrel with ⟨_, hrel⟩ | ⟨_, hrel⟩
          · rcases Prod.mk.inj (Result.ok_injective hrel) with ⟨rfl, rfl⟩
            exact ⟨hcore, rfl, rfl, hinv, hf, id, rfl, rfl, rfl, Nat.le_refl _,
              fun _ hc => by cases hc⟩
          · rcases bind_eq_ok hrel with ⟨⟨rel1, self2⟩, hmp, hrel⟩
            rcases Prod.mk.inj (Result.ok_injective hrel) with ⟨rfl, rfl⟩
            exact parse_views_minted_prefix_inv w64 hcore hinv hf hmp
        rcases hstep1 with
          ⟨hcore1, hbN1, hbK1, hinv1, hf1, hnone1, hv1, hcl1, hwr1, hgrow1, hrelB⟩
        dsimp only at h
        rcases bind_eq_ok h with ⟨⟨self2, exactB⟩, hexact, hEx⟩
        have hself2Eq : self2 = self1 := by
          rcases if_eq_ok_svb hexact with ⟨_, hexact⟩ | ⟨_, hexact⟩
          · rcases bind_eq_ok hexact with ⟨b4, _, hexact⟩
            rcases if_eq_ok_svb hexact with ⟨_, hexact⟩ | ⟨_, hexact⟩
            · exact (Prod.mk.inj (Result.ok_injective hexact)).1.symm
            · rcases bind_eq_ok hexact with ⟨_, _, hexact⟩
              exact (Prod.mk.inj (Result.ok_injective hexact)).1.symm
          · exact (Prod.mk.inj (Result.ok_injective hexact)).1.symm
        rw [hself2Eq] at hEx
        rcases if_eq_ok_svb hEx with ⟨_, hEx⟩ | ⟨_, hEx⟩
        · rcases Prod.mk.inj (Result.ok_injective hEx) with ⟨rfl, rfl⟩
          exact ⟨hcore1, hbN1, hbK1, hinv1, hf1, hnone1, by rw [hv1], by rw [hv1],
            hcl1, hwr1, hgrow1, .inr (Nat.lt_of_lt_of_le hn0 hgrow1)⟩
        · rcases bind_eq_ok hEx with ⟨s1, hs1, hS1⟩
          cases s1 with
          | inr p =>
            rcases p with ⟨out0, self0⟩
            rcases Prod.mk.inj (Result.ok_injective hS1) with ⟨rfl, rfl⟩
            cases relocated with
            | none => cases Result.ok_injective hs1
            | some candidate =>
              rcases bind_eq_ok hs1 with ⟨b4, _, hs1⟩
              rcases bind_eq_ok hs1 with ⟨s2, hs2, hs1⟩
              cases s2 with
              | inl _ => cases Result.ok_injective hs1
              | inr p2 =>
                cases Sum.inr.inj (Result.ok_injective hs1)
                rcases if_eq_ok_svb hs2 with ⟨_, hs2⟩ | ⟨_, hs2⟩
                · cases Result.ok_injective hs2
                · rcases bind_eq_ok hs2 with ⟨b5, _, hs2⟩
                  rcases if_eq_ok_svb hs2 with ⟨_, hs2⟩ | ⟨_, hs2⟩
                  · cases Result.ok_injective hs2
                  · rcases bind_eq_ok hs2 with ⟨m, hinsM, hs2⟩
                    rcases bind_eq_ok hs2 with ⟨m1, hinsL, hs2⟩
                    rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
                    rcases bind_eq_ok hs2 with ⟨gen, _, hs2⟩
                    rcases bind_eq_ok hs2 with ⟨self3, hrc, hs2⟩
                    rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2)) with ⟨rfl, rfl⟩
                    have hcand : candidate.val < sessionArenaLen self1.env.names := hrelB candidate rfl
                    rcases parse_views_mint_commit_svb hcore1 hinv1 hf1
                      (Nat.lt_of_lt_of_le hn0 hgrow1) hcand hinsM hinsL hrc with
                      ⟨hcore3, he3, hinv3, hf3, hcop3, hco3, hcl3⟩
                    refine ⟨hcore3, ?_, ?_, hinv3, hf3, ?_, ?_, ?_, ?_, ?_, ?_, .inr ?_⟩
                    · rw [he3]; exact hbN1
                    · rw [he3]; exact hbK1
                    · intro hn; rw [he3]; exact hnone1 hn
                    · rw [hcop3, hv1]
                    · rw [hco3, hv1]
                    · rw [hcl3]; exact hcl1
                    · rw [he3]; exact hwr1
                    · rw [he3]; exact hgrow1
                    · rw [he3]; exact hcand
          | inl p =>
            rcases p with ⟨self3, relocated1⟩
            have hself3Eq : self3 = self1 := by
              cases relocated with
              | none => exact (Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs1))).1.symm
              | some candidate =>
                rcases bind_eq_ok hs1 with ⟨b4, _, hs1⟩
                rcases bind_eq_ok hs1 with ⟨s2, hs2, hs1⟩
                cases s2 with
                | inr _ => cases Result.ok_injective hs1
                | inl mv =>
                  have hmv : mv = self1.views := by
                    rcases if_eq_ok_svb hs2 with ⟨_, hs2⟩ | ⟨_, hs2⟩
                    · exact (Sum.inl.inj (Result.ok_injective hs2)).symm
                    · rcases bind_eq_ok hs2 with ⟨b5, _, hs2⟩
                      rcases if_eq_ok_svb hs2 with ⟨_, hs2⟩ | ⟨_, hs2⟩
                      · exact (Sum.inl.inj (Result.ok_injective hs2)).symm
                      · rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
                        rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
                        rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
                        rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
                        rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
                        cases Result.ok_injective hs2
                  have hp := (Prod.mk.inj (Sum.inl.inj (Result.ok_injective hs1))).1
                  rw [← hp, hmv]
            rw [hself3Eq] at hS1
            rcases bind_eq_ok hS1 with ⟨base, _, hS1⟩
            rcases bind_eq_ok hS1 with ⟨⟨marker, e⟩, hstr, hS1⟩
            rcases parse_input_str_name_step_svb w64 hcore1 hinv1 hf1 hstr with
              ⟨hcore2, hbN2, hbK2, hinv2, hf2, hnone2, hwr2, hgrow2, _⟩
            rcases bind_eq_ok hS1 with ⟨⟨selfL, copy⟩, hloop, hS1⟩
            rcases parse_views_view_declaration_name_loop_inv_svb w64 marker _ 1#u32 selfL copy
              hcore2 hinv2 hf2 hloop with
              ⟨hcoreL, hbNL, hbKL, hinvL, hfL, hnoneL, hvL, hclL, hwrL, hgrowL, hcopyL⟩
            rcases bind_eq_ok hS1 with ⟨m, hinsM, hS1⟩
            rcases bind_eq_ok hS1 with ⟨m1, hinsL, hS1⟩
            rcases bind_eq_ok hS1 with ⟨_, _, hS1⟩
            rcases bind_eq_ok hS1 with ⟨gen, _, hS1⟩
            rcases bind_eq_ok hS1 with ⟨self4, hrc, hS1⟩
            rcases Prod.mk.inj (Result.ok_injective hS1) with ⟨rfl, rfl⟩
            have hgrowAll : sessionArenaLen self.env.names ≤ sessionArenaLen selfL.env.names :=
              Nat.le_trans hgrow1 (Nat.le_trans hgrow2 hgrowL)
            rcases parse_views_mint_commit_svb hcoreL hinvL hfL
              (Nat.lt_of_lt_of_le hn0 hgrowAll) hcopyL hinsM hinsL hrc with
              ⟨hcore4, he4, hinv4, hf4, hcop4, hco4, hcl4⟩
            refine ⟨hcore4, ?_, ?_, hinv4, hf4, ?_, ?_, ?_, ?_, ?_, ?_, .inr ?_⟩
            · rw [he4]; exact (hbNL.trans hbN2).trans hbN1
            · rw [he4]; exact (hbKL.trans hbK2).trans hbK1
            · intro hn; rw [he4]; exact hnoneL (hnone2 (hnone1 hn))
            · rw [hcop4, hvL, hv1]
            · rw [hco4, hvL, hv1]
            · rw [hcl4, hclL]; exact hcl1
            · rw [he4]; exact (hwrL.trans hwr2).trans hwr1
            · rw [he4]; exact hgrowAll
            · rw [he4]; exact hcopyL

/-- Explicit input-bound form (`hn`, no `SessionArenaBackingWF` needed):
`parse.views.Input.view_declaration_name` preserves all session invariants and both arena bases,
leaves `views.copies` and `views.copy_of` unchanged, and bounds `out.val`. -/
theorem parse_views_view_declaration_name_bounded (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {n out : Std.U32} {protect : Bool}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hn : n.val < sessionArenaLen self.env.names)
    (h : Kernel.parse.views.Input.view_declaration_name self n protect = .ok (out, self')) :
    SessionCoreWF self' ∧
    self'.env.names.base = self.env.names.base ∧
    self'.env.name_keys.base = self.env.name_keys.base ∧
    SessionViewsCopiesInv self' bounds ∧
    SessionNameInternFrames self'.env.name_intern niBounds ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.views.copies = self.views.copies ∧
    self'.views.copy_of = self.views.copy_of ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    out.val < sessionArenaLen self'.env.names := by
  rcases parse_views_view_declaration_name_core_svb w64 hcore hinv hf (fun _ _ => hn) h with
    ⟨hcore', hbN, hbK, hinv', hf', hnone', hcop, hco, hcl, hwr, hgrow, hout⟩
  refine ⟨hcore', hbN, hbK, hinv', hf', hnone', hcop, hco, hcl, hwr, hgrow, ?_⟩
  rcases hout with rfl | hlt
  · exact Nat.lt_of_lt_of_le hn hgrow
  · exact hlt

/-- Backing-derived form (`SessionArenaBackingWF self.env.name_keys`, arbitrary `n`):
`parse.views.Input.view_declaration_name` preserves all session invariants and both arena bases
for arbitrary `n`, and concludes `out = n ∨ out.val < sessionArenaLen self'.env.names`. -/
theorem parse_views_view_declaration_name_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {n out : Std.U32} {protect : Bool}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hb : SessionArenaBackingWF self.env.name_keys)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (h : Kernel.parse.views.Input.view_declaration_name self n protect = .ok (out, self')) :
    SessionCoreWF self' ∧
    self'.env.names.base = self.env.names.base ∧
    self'.env.name_keys.base = self.env.name_keys.base ∧
    SessionViewsCopiesInv self' bounds ∧
    SessionNameInternFrames self'.env.name_intern niBounds ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.views.copies = self.views.copies ∧
    self'.views.copy_of = self.views.copy_of ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    (out = n ∨ out.val < sessionArenaLen self'.env.names) :=
  parse_views_view_declaration_name_core_svb w64 hcore hinv hf
    (fun _ hcc => parse_views_has_copy_component_ok_lt hcore.2.2.1 hb hcc) h

/-- Explicit input-bound form for `parse.views.Input.declaration_name`. -/
theorem parse_views_declaration_name_bounded (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {n out : Std.U32}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hn : n.val < sessionArenaLen self.env.names)
    (h : Kernel.parse.views.Input.declaration_name self n = .ok (out, self')) :
    SessionCoreWF self' ∧
    self'.env.names.base = self.env.names.base ∧
    self'.env.name_keys.base = self.env.name_keys.base ∧
    SessionViewsCopiesInv self' bounds ∧
    SessionNameInternFrames self'.env.name_intern niBounds ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.views.copies = self.views.copies ∧
    self'.views.copy_of = self.views.copy_of ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    out.val < sessionArenaLen self'.env.names := by
  unfold Kernel.parse.views.Input.declaration_name at h
  exact parse_views_view_declaration_name_bounded w64 hcore hinv hf hn h

/-- Backing-derived form for `parse.views.Input.declaration_name` (arbitrary `n`). -/
theorem parse_views_declaration_name_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {n out : Std.U32}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hb : SessionArenaBackingWF self.env.name_keys)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (h : Kernel.parse.views.Input.declaration_name self n = .ok (out, self')) :
    SessionCoreWF self' ∧
    self'.env.names.base = self.env.names.base ∧
    self'.env.name_keys.base = self.env.name_keys.base ∧
    SessionViewsCopiesInv self' bounds ∧
    SessionNameInternFrames self'.env.name_intern niBounds ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.views.copies = self.views.copies ∧
    self'.views.copy_of = self.views.copy_of ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    (out = n ∨ out.val < sessionArenaLen self'.env.names) := by
  unfold Kernel.parse.views.Input.declaration_name at h
  exact parse_views_view_declaration_name_inv w64 hcore hb hinv hf h

/-- Explicit input-bound form for `parse.views.Input.replay_declaration_name`. -/
theorem parse_views_replay_declaration_name_bounded (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {n out : Std.U32}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hn : n.val < sessionArenaLen self.env.names)
    (h : Kernel.parse.views.Input.replay_declaration_name self n = .ok (out, self')) :
    SessionCoreWF self' ∧
    self'.env.names.base = self.env.names.base ∧
    self'.env.name_keys.base = self.env.name_keys.base ∧
    SessionViewsCopiesInv self' bounds ∧
    SessionNameInternFrames self'.env.name_intern niBounds ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.views.copies = self.views.copies ∧
    self'.views.copy_of = self.views.copy_of ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    out.val < sessionArenaLen self'.env.names := by
  unfold Kernel.parse.views.Input.replay_declaration_name at h
  exact parse_views_view_declaration_name_bounded w64 hcore hinv hf hn h

/-- Backing-derived form for `parse.views.Input.replay_declaration_name` (arbitrary `n`). -/
theorem parse_views_replay_declaration_name_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {n out : Std.U32}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hb : SessionArenaBackingWF self.env.name_keys)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (h : Kernel.parse.views.Input.replay_declaration_name self n = .ok (out, self')) :
    SessionCoreWF self' ∧
    self'.env.names.base = self.env.names.base ∧
    self'.env.name_keys.base = self.env.name_keys.base ∧
    SessionViewsCopiesInv self' bounds ∧
    SessionNameInternFrames self'.env.name_intern niBounds ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.views.copies = self.views.copies ∧
    self'.views.copy_of = self.views.copy_of ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    (out = n ∨ out.val < sessionArenaLen self'.env.names) := by
  unfold Kernel.parse.views.Input.replay_declaration_name at h
  exact parse_views_view_declaration_name_inv w64 hcore hb hinv hf h

/-! ## `display`, `display_name`, and direct callers of `ModuleViews.register` -/

private theorem parse_views_display_inv_aux (w64 : System.Platform.numBits = 64)
    {bounds niBounds : List Nat} (self : Kernel.parse.Input) :
    ∀ (n d : Std.U32) (self' : Kernel.parse.Input),
      SessionCoreWF self →
      SessionViewsCopiesInv self bounds →
      SessionNameInternFrames self.env.name_intern niBounds →
      Kernel.parse.views.Input.display self n = .ok (d, self') →
      SessionCoreWF self' ∧
      self'.env.names.base = self.env.names.base ∧
      self'.env.name_keys.base = self.env.name_keys.base ∧
      SessionViewsCopiesInv self' bounds ∧
      SessionNameInternFrames self'.env.name_intern niBounds ∧
      (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
      self'.views = self.views ∧
      self'.clique = self.clique ∧
      self'.env.written = self.env.written ∧
      sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
      (d = n ∨ d.val < sessionArenaLen self'.env.names) := by
  partial_induct Kernel.parse.views.Input.display
  intro rec_call ih n d self' hcore hinv hf hstep
  dsimp only at hstep
  rcases bind_eq_ok hstep with ⟨o, ho, hstep⟩
  rcases bind_eq_ok hstep with ⟨o1, ho1, hstep⟩
  cases o1 with
  | some found =>
    rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, rfl⟩
    have hfound : found.val < sessionArenaLen self.env.names := by
      cases o with
      | some d0 =>
        have hd0 : d0 = found := Option.some.inj (Result.ok_injective ho1)
        subst hd0
        have hmem := storage_map_get_flat_none_mem lawfulEq_u32 hinv.2.2.1.2 ho
        exact hinv.2.2.1.1 (n, d0) hmem
      | none =>
        have hmget : Kernel.storage.Map.get Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
            Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash
            core.cmp.EqU32 Kernel.U32.Insts.Leap_kernelStorageStableHash
            (core.borrow.Borrow.Blanket Std.U32)
            Kernel.PairU32U32.Insts.Leap_kernelStoragePageRecord
            self.views.minted n = .ok (some found) := by
          simpa [core.option.Option.or_else,
            Kernel.parse.views.Input.display.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared0U32,
            Kernel.parse.views.Input.display.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared0U32.call_once]
            using ho1
        have hmem := storage_map_get_flat_none_mem lawfulEq_u32 hinv.2.2.2.2.2 hmget
        exact hinv.2.2.2.2.1 (n, found) hmem
    exact ⟨hcore, rfl, rfl, hinv, hf, id, rfl, rfl, rfl, Nat.le_refl _, .inr hfound⟩
  | none =>
    rcases bind_eq_ok hstep with ⟨nk, _, hstep⟩
    rcases bind_eq_ok hstep with ⟨nk1, _, hstep⟩
    cases nk1 with
    | Root =>
      rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, rfl⟩
      exact ⟨hcore, rfl, rfl, hinv, hf, id, rfl, rfl, rfl, Nat.le_refl _, .inl rfl⟩
    | Str pre s =>
      rcases bind_eq_ok hstep with ⟨⟨p, self1⟩, hrec, hstep⟩
      rcases ih pre p self1 hcore hinv hf hrec with
        ⟨hcore1, hbN1, hbK1, hinv1, hf1, hnone1, hv1, hcl1, hwr1, hgrow1, _⟩
      rcases if_eq_ok_svb hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
      · rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, rfl⟩
        exact ⟨hcore1, hbN1, hbK1, hinv1, hf1, hnone1, hv1, hcl1, hwr1, hgrow1, .inl rfl⟩
      · rcases bind_eq_ok hstep with ⟨s1, _, hstep⟩
        rcases bind_eq_ok hstep with ⟨⟨n1, e⟩, hstr, hstep⟩
        rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, rfl⟩
        rcases parse_input_str_name_step_svb w64 hcore1 hinv1 hf1 hstr with
          ⟨hcore2, hbN2, hbK2, hinv2, hf2, hnone2, hwr2, hgrow2, hn1⟩
        exact ⟨hcore2, hbN2.trans hbN1, hbK2.trans hbK1, hinv2, hf2,
          fun hn => hnone2 (hnone1 hn), hv1, hcl1, hwr2.trans hwr1,
          Nat.le_trans hgrow1 hgrow2, .inr hn1⟩
    | Num pre i =>
      rcases bind_eq_ok hstep with ⟨⟨p, self1⟩, hrec, hstep⟩
      rcases ih pre p self1 hcore hinv hf hrec with
        ⟨hcore1, hbN1, hbK1, hinv1, hf1, hnone1, hv1, hcl1, hwr1, hgrow1, _⟩
      rcases if_eq_ok_svb hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
      · rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, rfl⟩
        exact ⟨hcore1, hbN1, hbK1, hinv1, hf1, hnone1, hv1, hcl1, hwr1, hgrow1, .inl rfl⟩
      · rcases bind_eq_ok hstep with ⟨⟨n1, e⟩, hnum, hstep⟩
        rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, rfl⟩
        rcases parse_input_num_name_step_svb w64 hcore1 hinv1 hf1 hnum with
          ⟨hcore2, hbN2, hbK2, hinv2, hf2, hnone2, hwr2, hgrow2, hn1⟩
        exact ⟨hcore2, hbN2.trans hbN1, hbK2.trans hbK1, hinv2, hf2,
          fun hn => hnone2 (hnone1 hn), hv1, hcl1, hwr2.trans hwr1,
          Nat.le_trans hgrow1 hgrow2, .inr hn1⟩

/-- `parse.views.Input.display` preserves all session invariants and both arena bases for
arbitrary `n` without needing `SessionArenaBackingWF`, leaving `views` unchanged and returning
either `d = n` or a bounded handle `d.val < sessionArenaLen self'.env.names`. -/
theorem parse_views_display_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {n d : Std.U32}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (h : Kernel.parse.views.Input.display self n = .ok (d, self')) :
    SessionCoreWF self' ∧
    self'.env.names.base = self.env.names.base ∧
    self'.env.name_keys.base = self.env.name_keys.base ∧
    SessionViewsCopiesInv self' bounds ∧
    SessionNameInternFrames self'.env.name_intern niBounds ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.views = self.views ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    (d = n ∨ d.val < sessionArenaLen self'.env.names) :=
  parse_views_display_inv_aux w64 self n d self' hcore hinv hf h

/-- `parse.views.Input.display_name` preserves all session invariants and both arena bases for
arbitrary `n` without needing `SessionArenaBackingWF`, returning `d = n ∨ d.val < sessionArenaLen`. -/
theorem parse_views_display_name_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {n d : Std.U32}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (h : Kernel.parse.views.Input.display_name self n = .ok (d, self')) :
    SessionCoreWF self' ∧
    self'.env.names.base = self.env.names.base ∧
    self'.env.name_keys.base = self.env.name_keys.base ∧
    SessionViewsCopiesInv self' bounds ∧
    SessionNameInternFrames self'.env.name_intern niBounds ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.views = self.views ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    (d = n ∨ d.val < sessionArenaLen self'.env.names) := by
  unfold Kernel.parse.views.Input.display_name at h
  rcases bind_eq_ok h with ⟨i, _, h⟩
  rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨i1, _, h⟩
    rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, rfl⟩
      exact ⟨hcore, rfl, rfl, hinv, hf, id, rfl, rfl, rfl, Nat.le_refl _, .inl rfl⟩
    · exact parse_views_display_inv w64 hcore hinv hf h
  · exact parse_views_display_inv w64 hcore hinv hf h

/-- Bounded corollary for `parse.views.Input.display_name`: given `hn : n.val < sessionArenaLen`,
the returned display handle satisfies `d.val < sessionArenaLen self'.env.names`. -/
theorem parse_views_display_name_bounded (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {n d : Std.U32}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hn : n.val < sessionArenaLen self.env.names)
    (h : Kernel.parse.views.Input.display_name self n = .ok (d, self')) :
    SessionCoreWF self' ∧
    self'.env.names.base = self.env.names.base ∧
    self'.env.name_keys.base = self.env.name_keys.base ∧
    SessionViewsCopiesInv self' bounds ∧
    SessionNameInternFrames self'.env.name_intern niBounds ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.views = self.views ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
    d.val < sessionArenaLen self'.env.names := by
  rcases parse_views_display_name_inv w64 hcore hinv hf h with
    ⟨hcore', hbN, hbK, hinv', hf', hnone', hv, hcl, hwr, hgrow, hd⟩
  refine ⟨hcore', hbN, hbK, hinv', hf', hnone', hv, hcl, hwr, hgrow, ?_⟩
  rcases hd with rfl | hlt
  · exact Nat.lt_of_lt_of_le hn hgrow
  · exact hlt

/-- `parse.views.Input.register_artifact_declaration` preserves `SessionCoreWF`,
`SessionViewsCopiesInv`, `env`, and `clique`, given explicit bounds on `declName` and `display`. -/
theorem parse_views_register_artifact_declaration_inv
    {self self' : Kernel.parse.Input} {declName display : Std.U32}
    {bounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hname : declName.val < sessionArenaLen self.env.names)
    (hdisp : display.val < sessionArenaLen self.env.names)
    (h : Kernel.parse.views.Input.register_artifact_declaration self declName display = .ok self') :
    SessionCoreWF self' ∧
    SessionViewsCopiesInv self' bounds ∧
    self'.env = self.env ∧
    self'.clique = self.clique := by
  unfold Kernel.parse.views.Input.register_artifact_declaration at h
  rcases bind_eq_ok h with ⟨⟨b, mv⟩, hreg, h⟩
  rcases parse_views_register_inv hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.1
    hcore.2.2.2.2.2.2.1 hname hdisp hreg with
    ⟨hcB', hcF', hcoB', hcoF', hlB', hmEq', _, _⟩
  have hcoreMid : SessionCoreWF { self with views := mv } :=
    ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1,
     hcore.2.2.2.2.2.1, hlB', hcore.2.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.2⟩
  have hinvMid : SessionViewsCopiesInv { self with views := mv } bounds := by
    refine ⟨hcB', hcF', hcoB', hcoF', ?_⟩
    rw [hmEq']; exact hinv.2.2.2.2
  rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases parse_views_refresh_context_views_env_eq h with ⟨hv, he, hcl, hnames⟩
    have hcore' := session_core_wf_of_fields_svb hcoreMid hv he hcl hnames
    have hinv' : SessionViewsCopiesInv self' bounds := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hv, he]; exact hinvMid.1
      · rw [hv]; exact hinvMid.2.1
      · rw [hv, he]; exact hinvMid.2.2.1
      · rw [hv]; exact hinvMid.2.2.2.1
      · rw [hv, he]; exact hinvMid.2.2.2.2
    exact ⟨hcore', hinv', he, hcl⟩
  · cases Result.ok_injective h
    exact ⟨hcoreMid, hinvMid, rfl, rfl⟩

private theorem parse_views_register_installed_loop0_inv_svb (w64 : System.Platform.numBits = 64)
    (types : Slice Std.U32) {bounds niBounds : List Nat} :
    ∀ (self : Kernel.parse.Input) (installed : alloc.vec.Vec Std.U32) (i : Std.Usize)
      (self' : Kernel.parse.Input) (installed' : alloc.vec.Vec Std.U32) (i' : Std.Usize),
      SessionCoreWF self →
      SessionViewsCopiesInv self bounds →
      SessionNameInternFrames self.env.name_intern niBounds →
      (∀ x ∈ installed.val, x.val < sessionArenaLen self.env.names) →
      Kernel.parse.views.Input.register_installed_loop0 types self installed i =
        .ok (self', installed', i') →
      SessionCoreWF self' ∧
      self'.env.names.base = self.env.names.base ∧
      self'.env.name_keys.base = self.env.name_keys.base ∧
      SessionViewsCopiesInv self' bounds ∧
      SessionNameInternFrames self'.env.name_intern niBounds ∧
      (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
      self'.views = self.views ∧
      self'.clique = self.clique ∧
      self'.env.written = self.env.written ∧
      sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
      (∀ x ∈ installed'.val, x.val < sessionArenaLen self'.env.names) := by
  partial_induct Kernel.parse.views.Input.register_installed_loop0
  intro rec_call ih self installed i self' installed' i' hcore hinv hf hinst hstep
  dsimp only at hstep
  rcases if_eq_ok_svb hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
  · rcases bind_eq_ok hstep with ⟨i2, _, hstep⟩
    rcases bind_eq_ok hstep with ⟨⟨i3, e⟩, hstr, hstep⟩
    rcases parse_input_str_name_step_svb w64 hcore hinv hf hstr with
      ⟨hcore1, hbN1, hbK1, hinv1, hf1, hnone1, hwr1, hgrow1, hi3⟩
    rcases bind_eq_ok hstep with ⟨inst1, hpush, hstep⟩
    rcases bind_eq_ok hstep with ⟨i4, _, hstep⟩
    have hinst1 : ∀ x ∈ inst1.val, x.val < sessionArenaLen e.names := by
      intro x hx
      rw [vec_push_val_svb hpush, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Nat.lt_of_lt_of_le (hinst x hx) hgrow1
      · exact hi3
    rcases ih { self with env := e } inst1 i4 self' installed' i' hcore1 hinv1 hf1 hinst1 hstep with
      ⟨hcore2, hbN2, hbK2, hinv2, hf2, hnone2, hv2, hcl2, hwr2, hgrow2, hinst2⟩
    exact ⟨hcore2, hbN2.trans hbN1, hbK2.trans hbK1, hinv2, hf2,
      fun hn => hnone2 (hnone1 hn), hv2, hcl2, hwr2.trans hwr1,
      Nat.le_trans hgrow1 hgrow2, hinst2⟩
  · rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, hp⟩
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact ⟨hcore, rfl, rfl, hinv, hf, id, rfl, rfl, rfl, Nat.le_refl _, hinst⟩

private theorem parse_views_register_installed_loop1_inv_svb (w64 : System.Platform.numBits = 64)
    {bounds niBounds : List Nat} (i1 : Std.Usize) (first first1 : Std.U32) (nested : Std.Usize) :
    ∀ (self : Kernel.parse.Input) (installed : alloc.vec.Vec Std.U32) (k : Std.Usize)
      (self' : Kernel.parse.Input) (installed' : alloc.vec.Vec Std.U32),
      SessionCoreWF self →
      SessionViewsCopiesInv self bounds →
      SessionNameInternFrames self.env.name_intern niBounds →
      (∀ x ∈ installed.val, x.val < sessionArenaLen self.env.names) →
      Kernel.parse.views.Input.register_installed_loop1 self installed i1 first first1
        nested k = .ok (self', installed') →
      SessionCoreWF self' ∧
      self'.env.names.base = self.env.names.base ∧
      self'.env.name_keys.base = self.env.name_keys.base ∧
      SessionViewsCopiesInv self' bounds ∧
      SessionNameInternFrames self'.env.name_intern niBounds ∧
      (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
      self'.views = self.views ∧
      self'.clique = self.clique ∧
      self'.env.written = self.env.written ∧
      sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names ∧
      (∀ x ∈ installed'.val, x.val < sessionArenaLen self'.env.names) := by
  partial_induct Kernel.parse.views.Input.register_installed_loop1
  intro rec_call ih self installed k self' installed' hcore hinv hf hinst hstep
  dsimp only at hstep
  rcases if_eq_ok_svb hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
  · rcases bind_eq_ok hstep with ⟨k1, _, hstep⟩
    rcases bind_eq_ok hstep with ⟨_, _, hstep⟩
    rcases bind_eq_ok hstep with ⟨_, _, hstep⟩
    rcases bind_eq_ok hstep with ⟨_, _, hstep⟩
    rcases bind_eq_ok hstep with ⟨s, _, hstep⟩
    rcases bind_eq_ok hstep with ⟨⟨i3, e⟩, hstr, hstep⟩
    rcases parse_input_str_name_step_svb w64 hcore hinv hf hstr with
      ⟨hcore1, hbN1, hbK1, hinv1, hf1, hnone1, hwr1, hgrow1, hi3⟩
    rcases bind_eq_ok hstep with ⟨inst1, hpush, hstep⟩
    have hinst1 : ∀ x ∈ inst1.val, x.val < sessionArenaLen e.names := by
      intro x hx
      rw [vec_push_val_svb hpush, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Nat.lt_of_lt_of_le (hinst x hx) hgrow1
      · exact hi3
    rcases ih { self with env := e } inst1 k1 self' installed'
      hcore1 hinv1 hf1 hinst1 hstep with
      ⟨hcore2, hbN2, hbK2, hinv2, hf2, hnone2, hv2, hcl2, hwr2, hgrow2, hinst2⟩
    exact ⟨hcore2, hbN2.trans hbN1, hbK2.trans hbK1, hinv2, hf2,
      fun hn => hnone2 (hnone1 hn), hv2, hcl2, hwr2.trans hwr1,
      Nat.le_trans hgrow1 hgrow2, hinst2⟩
  · rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, rfl⟩
    exact ⟨hcore, rfl, rfl, hinv, hf, id, rfl, rfl, rfl, Nat.le_refl _, hinst⟩

private theorem parse_views_register_installed_loop2_inv_svb (w64 : System.Platform.numBits = 64)
    {bounds niBounds : List Nat} (installed : alloc.vec.Vec Std.U32) :
    ∀ (self : Kernel.parse.Input) (changed : Bool) (i : Std.Usize)
      (self' : Kernel.parse.Input) (changed' : Bool),
      SessionCoreWF self →
      SessionViewsCopiesInv self bounds →
      SessionNameInternFrames self.env.name_intern niBounds →
      (∀ x ∈ installed.val, x.val < sessionArenaLen self.env.names) →
      Kernel.parse.views.Input.register_installed_loop2 self installed changed i =
        .ok (self', changed') →
      SessionCoreWF self' ∧
      self'.env.names.base = self.env.names.base ∧
      self'.env.name_keys.base = self.env.name_keys.base ∧
      SessionViewsCopiesInv self' bounds ∧
      SessionNameInternFrames self'.env.name_intern niBounds ∧
      (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
      self'.clique = self.clique ∧
      self'.env.written = self.env.written ∧
      sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names := by
  partial_induct Kernel.parse.views.Input.register_installed_loop2
  intro rec_call ih self changed i self' changed' hcore hinv hf hinst hstep
  dsimp only at hstep
  rcases if_eq_ok_svb hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
  · rcases bind_eq_ok hstep with ⟨n, hnIdx, hstep⟩
    rcases bind_eq_ok hstep with ⟨i2, _, hstep⟩
    rcases bind_eq_ok hstep with ⟨⟨disp, self1⟩, hdisp, hstep⟩
    have hnB : n.val < sessionArenaLen self.env.names :=
      hinst n (vec_index_u32_mem_svb hnIdx)
    rcases parse_views_display_name_bounded w64 hcore hinv hf hnB hdisp with
      ⟨hcore1, hbN1, hbK1, hinv1, hf1, hnone1, _, hcl1, hwr1, hgrow1, hdispB⟩
    rcases bind_eq_ok hstep with ⟨⟨b, mv⟩, hreg, hstep⟩
    rcases parse_views_register_inv hinv1.1 hinv1.2.1 hinv1.2.2.1 hinv1.2.2.2.1
      hcore1.2.2.2.2.2.2.1 (Nat.lt_of_lt_of_le hnB hgrow1) hdispB hreg with
      ⟨hcB', hcF', hcoB', hcoF', hlB', hmEq', _, _⟩
    have hcore2 : SessionCoreWF { self1 with views := mv } :=
      ⟨hcore1.1, hcore1.2.1, hcore1.2.2.1, hcore1.2.2.2.1, hcore1.2.2.2.2.1,
       hcore1.2.2.2.2.2.1, hlB', hcore1.2.2.2.2.2.2.2.1, hcore1.2.2.2.2.2.2.2.2⟩
    have hinv2 : SessionViewsCopiesInv { self1 with views := mv } bounds := by
      refine ⟨hcB', hcF', hcoB', hcoF', ?_⟩
      rw [hmEq']; exact hinv1.2.2.2.2
    have hinst1 : ∀ x ∈ installed.val, x.val < sessionArenaLen self1.env.names :=
      fun x hx => Nat.lt_of_lt_of_le (hinst x hx) hgrow1
    rcases ih { self1 with views := mv } (changed || b) i2 self' changed'
      hcore2 hinv2 hf1 hinst1 hstep with
      ⟨hcore3, hbN3, hbK3, hinv3, hf3, hnone3, hcl3, hwr3, hgrow3⟩
    exact ⟨hcore3, hbN3.trans hbN1, hbK3.trans hbK1, hinv3, hf3,
      fun hn => hnone3 (hnone1 hn), hcl3.trans hcl1, hwr3.trans hwr1,
      Nat.le_trans hgrow1 hgrow3⟩
  · rcases Prod.mk.inj (Result.ok_injective hstep) with ⟨rfl, rfl⟩
    exact ⟨hcore, rfl, rfl, hinv, hf, id, rfl, rfl, Nat.le_refl _⟩

/-- `parse.views.Input.register_installed` preserves `SessionCoreWF`, both arena bases,
`SessionViewsCopiesInv`, `SessionNameInternFrames`, `clique`, `env.written`, and arena growth,
given only `hnames : ∀ n ∈ names.val, n.val < sessionArenaLen self.env.names` (bounds on all
generated recursor names and `display_name` results are derived internally). -/
theorem parse_views_register_installed_inv (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {names types : Slice Std.U32}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hnames : ∀ n ∈ names.val, n.val < sessionArenaLen self.env.names)
    (h : Kernel.parse.views.Input.register_installed self names types = .ok self') :
    SessionCoreWF self' ∧
    self'.env.names.base = self.env.names.base ∧
    self'.env.name_keys.base = self.env.name_keys.base ∧
    SessionViewsCopiesInv self' bounds ∧
    SessionNameInternFrames self'.env.name_intern niBounds ∧
    (self.env.compact_name_intern = none → self'.env.compact_name_intern = none) ∧
    self'.clique = self.clique ∧
    self'.env.written = self.env.written ∧
    sessionArenaLen self.env.names ≤ sessionArenaLen self'.env.names := by
  unfold Kernel.parse.views.Input.register_installed at h
  rcases bind_eq_ok h with ⟨installed, htoVec, h⟩
  have hinst0 : ∀ x ∈ installed.val, x.val < sessionArenaLen self.env.names := by
    intro x hx
    rw [slice_to_vec_u32_val_svb htoVec] at hx
    exact hnames x hx
  rcases bind_eq_ok h with ⟨⟨self1, installed1, i⟩, hloop0, h⟩
  rcases parse_views_register_installed_loop0_inv_svb w64 types self installed 0#usize
    self1 installed1 i hcore hinv hf hinst0 hloop0 with
    ⟨hcore1, hbN1, hbK1, hinv1, hf1, hnone1, _, hcl1, hwr1, hgrow1, hinst1⟩
  rcases bind_eq_ok h with ⟨o, _, h⟩
  rcases bind_eq_ok h with ⟨⟨self2, installed2⟩, hstep2, h⟩
  have h2 :
      SessionCoreWF self2 ∧
      self2.env.names.base = self1.env.names.base ∧
      self2.env.name_keys.base = self1.env.name_keys.base ∧
      SessionViewsCopiesInv self2 bounds ∧
      SessionNameInternFrames self2.env.name_intern niBounds ∧
      (self1.env.compact_name_intern = none → self2.env.compact_name_intern = none) ∧
      self2.clique = self1.clique ∧
      self2.env.written = self1.env.written ∧
      sessionArenaLen self1.env.names ≤ sessionArenaLen self2.env.names ∧
      (∀ x ∈ installed2.val, x.val < sessionArenaLen self2.env.names) := by
    cases o with
    | none =>
      rcases Prod.mk.inj (Result.ok_injective hstep2) with ⟨rfl, rfl⟩
      exact ⟨hcore1, rfl, rfl, hinv1, hf1, id, rfl, rfl, Nat.le_refl _, hinst1⟩
    | some first =>
      rcases bind_eq_ok hstep2 with ⟨r, _, hstep2⟩
      cases r with
      | Err _ => simp at hstep2
      | Ok d =>
        cases hd : d.kind with
        | Inductive _ _ _ _ _ nested _ _ _ =>
          simp only [hd] at hstep2
          rcases parse_views_register_installed_loop1_inv_svb w64 i first first nested
            self1 installed1 0#usize self2 installed2 hcore1 hinv1 hf1 hinst1 hstep2 with
            ⟨hcore2, hbN2, hbK2, hinv2, hf2, hnone2, _, hcl2, hwr2, hgrow2, hinst2⟩
          exact ⟨hcore2, hbN2, hbK2, hinv2, hf2, hnone2, hcl2, hwr2, hgrow2, hinst2⟩
        | _ => simp only [hd] at hstep2; simp at hstep2
  rcases h2 with ⟨hcore2, hbN2, hbK2, hinv2, hf2, hnone2, hcl2, hwr2, hgrow2, hinst2⟩
  rcases bind_eq_ok h with ⟨⟨self3, changed⟩, hloop2, h⟩
  rcases parse_views_register_installed_loop2_inv_svb w64 installed2 self2 false 0#usize
    self3 changed hcore2 hinv2 hf2 hinst2 hloop2 with
    ⟨hcore3, hbN3, hbK3, hinv3, hf3, hnone3, hcl3, hwr3, hgrow3⟩
  rcases bind_eq_ok h with ⟨self4, hstep4, h⟩
  have h4 :
      SessionCoreWF self4 ∧
      SessionViewsCopiesInv self4 bounds ∧
      self4.env = self3.env ∧
      self4.clique = self3.clique := by
    rcases if_eq_ok_svb hstep4 with ⟨_, hstep4⟩ | ⟨_, hstep4⟩
    · rcases parse_views_refresh_context_views_env_eq hstep4 with ⟨hv, he, hcl, hnames4⟩
      have hcore4 := session_core_wf_of_fields_svb hcore3 hv he hcl hnames4
      have hinv4 : SessionViewsCopiesInv self4 bounds := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hv, he]; exact hinv3.1
        · rw [hv]; exact hinv3.2.1
        · rw [hv, he]; exact hinv3.2.2.1
        · rw [hv]; exact hinv3.2.2.2.1
        · rw [hv, he]; exact hinv3.2.2.2.2
      exact ⟨hcore4, hinv4, he, hcl⟩
    · cases Result.ok_injective hstep4
      exact ⟨hcore3, hinv3, rfl, rfl⟩
  rcases h4 with ⟨hcore4, hinv4, he4, hcl4⟩
  rcases bind_eq_ok h with ⟨b, _, h⟩
  have hfin : SessionCoreWF self' ∧ SessionViewsCopiesInv self' bounds ∧
      self'.env = self4.env ∧ self'.clique = self4.clique := by
    rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h
      exact ⟨hcore4, hinv4, rfl, rfl⟩
    · cases Result.ok_injective h
      exact ⟨hcore4, hinv4, rfl, rfl⟩
  rcases hfin with ⟨hcore', hinv', he', hcl'⟩
  have heAll : self'.env = self3.env := he'.trans he4
  refine ⟨hcore', ?_, ?_, hinv', ?_, ?_, ?_, ?_, ?_⟩
  · rw [heAll]; exact (hbN3.trans hbN2).trans hbN1
  · rw [heAll]; exact (hbK3.trans hbK2).trans hbK1
  · rw [heAll]; exact hf3
  · intro hn; rw [heAll]; exact hnone3 (hnone2 (hnone1 hn))
  · exact ((hcl'.trans hcl4).trans hcl3).trans (hcl2.trans hcl1)
  · rw [heAll]; exact (hwr3.trans hwr2).trans hwr1
  · rw [heAll]; exact Nat.le_trans hgrow1 (Nat.le_trans hgrow2 hgrow3)

/-! ## Environment snapshot and retire backing wrappers -/

/-- `Environment.snapshot_for_checking` preserves `SessionArenaBackingWF` on the returned parent
environment's `names` and `name_keys`, assuming `w64` and both arenas have length `< 2 ^ 64`. -/
theorem env_snapshot_for_checking_arena_backing_wf (w64 : System.Platform.numBits = 64)
    {e e' : Kernel.env.Environment}
    {snap : alloc.sync.Arc Kernel.env.Environment}
    {lease : Kernel.env.SnapshotLease}
    (hlenN : sessionArenaLen e.names < 2 ^ 64)
    (hlenK : sessionArenaLen e.name_keys < 2 ^ 64)
    (hbN : SessionArenaBackingWF e.names)
    (hbK : SessionArenaBackingWF e.name_keys)
    (h : Kernel.env.Environment.snapshot_for_checking e = .ok ((snap, lease), e')) :
    SessionArenaBackingWF e'.names ∧ SessionArenaBackingWF e'.name_keys := by
  unfold Kernel.env.Environment.snapshot_for_checking at h
  rcases bind_eq_ok h with ⟨⟨b, a⟩, ha, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨b1, a1⟩, ha1, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨⟨_, _⟩, a3⟩, ha3, h⟩
  rcases bind_eq_ok h with ⟨⟨⟨_, _⟩, a4⟩, ha4, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
  have hbN1 := arena_freeze_backing_wf w64 hlenN hbN ha
  have hbK1 := arena_freeze_backing_wf w64 hlenK hbK ha1
  exact ⟨(arena_fork_leased_backing_wf hbN1 ha3).2.2.2,
         (arena_fork_leased_backing_wf hbK1 ha4).2.2.2⟩

/-- `Environment.retire_snapshot` preserves `SessionArenaBackingWF` on the parent environment's
`names` and `name_keys`. -/
theorem env_retire_snapshot_arena_backing_wf
    {e e' : Kernel.env.Environment} {lease : Kernel.env.SnapshotLease}
    (hbN : SessionArenaBackingWF e.names)
    (hbK : SessionArenaBackingWF e.name_keys)
    (h : Kernel.env.Environment.retire_snapshot e lease = .ok e') :
    SessionArenaBackingWF e'.names ∧ SessionArenaBackingWF e'.name_keys := by
  unfold Kernel.env.Environment.retire_snapshot at h
  rcases bind_eq_ok h with ⟨a, ha, h⟩
  rcases bind_eq_ok h with ⟨a1, ha1, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  cases Result.ok_injective h
  exact ⟨(arena_retire_backing_wf hbN ha).2,
         (arena_retire_backing_wf hbK ha1).2⟩

/-! ## Unconditional index-map equality for replay view helpers -/

private theorem refresh_context_index_maps_eq_svb {self self' : Kernel.parse.Input} {force : Bool}
    (h : Kernel.parse.views.Input.refresh_context self force = .ok self') :
    self.names = self'.names ∧ self.levels = self'.levels ∧ self.exprs = self'.exprs := by
  unfold Kernel.parse.views.Input.refresh_context at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  split at h
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    split at h
    · cases Result.ok_injective h
      exact ⟨rfl, rfl, rfl⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h
      exact ⟨rfl, rfl, rfl⟩

private theorem relocate_minted_prefix_index_maps_eq_svb (self : Kernel.parse.Input) :
    ∀ (n : Std.U32) (o : Option Std.U32) (self' : Kernel.parse.Input),
      Kernel.parse.views.Input.relocate_minted_prefix self n = .ok (o, self') →
      self.names = self'.names ∧ self.levels = self'.levels ∧ self.exprs = self'.exprs := by
  partial_induct Kernel.parse.views.Input.relocate_minted_prefix
  intro _ ih n o self' h
  dsimp only at h
  rcases bind_eq_ok h with ⟨nk, _, h⟩
  rcases bind_eq_ok h with ⟨nk1, _, h⟩
  cases nk1 with
  | Root =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | Str pre s =>
    rcases bind_eq_ok h with ⟨o0, _, h⟩
    rcases bind_eq_ok h with ⟨s1, hs1, h⟩
    cases s1 with
    | inl _ =>
      rcases bind_eq_ok h with ⟨⟨o1, self1⟩, hrec, h⟩
      have h1 := ih pre o1 self1 hrec
      cases o1 with
      | none =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact h1
      | some val =>
        rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact h1
    | inr p =>
      cases Result.ok_injective h
      cases o0 with
      | none => cases Result.ok_injective hs1
      | some copy =>
        rcases bind_eq_ok hs1 with ⟨b, _, hs1⟩
        rcases if_eq_ok_svb hs1 with ⟨_, hs1⟩ | ⟨_, hs1⟩
        · rcases bind_eq_ok hs1 with ⟨_, _, hs1⟩
          rcases bind_eq_ok hs1 with ⟨⟨_, _⟩, _, hs1⟩
          rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1)) with ⟨-, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
        · cases Result.ok_injective hs1
  | Num pre i =>
    rcases bind_eq_ok h with ⟨o0, _, h⟩
    rcases bind_eq_ok h with ⟨s1, hs1, h⟩
    cases s1 with
    | inl _ =>
      rcases bind_eq_ok h with ⟨⟨o1, self1⟩, hrec, h⟩
      have h1 := ih pre o1 self1 hrec
      cases o1 with
      | none =>
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact h1
      | some val =>
        rcases bind_eq_ok h with ⟨⟨_, _⟩, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact h1
    | inr p =>
      cases Result.ok_injective h
      cases o0 with
      | none => cases Result.ok_injective hs1
      | some copy =>
        rcases bind_eq_ok hs1 with ⟨b, _, hs1⟩
        rcases if_eq_ok_svb hs1 with ⟨_, hs1⟩ | ⟨_, hs1⟩
        · rcases bind_eq_ok hs1 with ⟨⟨_, _⟩, _, hs1⟩
          rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1)) with ⟨-, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
        · cases Result.ok_injective hs1

private theorem minted_prefix_index_maps_eq_svb
    {self self' : Kernel.parse.Input} {n : Std.U32} {o : Option Std.U32}
    (h : Kernel.parse.views.Input.minted_prefix self n = .ok (o, self')) :
    self.names = self'.names ∧ self.levels = self'.levels ∧ self.exprs = self'.exprs := by
  unfold Kernel.parse.views.Input.minted_prefix at h
  rcases bind_eq_ok h with ⟨i, _, h⟩
  rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · exact relocate_minted_prefix_index_maps_eq_svb self n o self' h

private theorem view_declaration_name_loop_index_maps_eq_svb (marker : Std.U32) :
    ∀ (i : Kernel.parse.Input) (k : Std.U32) (i' : Kernel.parse.Input) (copy : Std.U32),
      Kernel.parse.views.Input.view_declaration_name_loop i marker k = .ok (i', copy) →
      i.names = i'.names ∧ i.levels = i'.levels ∧ i.exprs = i'.exprs := by
  partial_induct Kernel.parse.views.Input.view_declaration_name_loop
  intro _ ih i k i' copy h
  dsimp only at h
  rcases bind_eq_ok h with ⟨bu, _, h⟩
  rcases bind_eq_ok h with ⟨⟨c, e⟩, _, h⟩
  rcases bind_eq_ok h with ⟨b, _, h⟩
  rcases bind_eq_ok h with ⟨s, hs, h⟩
  cases s with
  | inl mv =>
    rcases bind_eq_ok h with ⟨k1, _, h⟩
    exact ih { i with env := e, views := mv } k1 i' copy h
  | inr p =>
    cases Result.ok_injective h
    rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
    · cases Result.ok_injective hs
    · rcases bind_eq_ok hs with ⟨b1, _, hs⟩
      rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
      · cases Result.ok_injective hs
      · rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs)) with ⟨rfl, -⟩
        exact ⟨rfl, rfl, rfl⟩

private theorem view_declaration_name_index_maps_eq_svb
    {self self' : Kernel.parse.Input} {n out : Std.U32} {protect : Bool}
    (h : Kernel.parse.views.Input.view_declaration_name self n protect = .ok (out, self')) :
    self.names = self'.names ∧ self.levels = self'.levels ∧ self.exprs = self'.exprs := by
  unfold Kernel.parse.views.Input.view_declaration_name at h
  dsimp only at h
  rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · rcases bind_eq_ok h with ⟨o, _, h⟩
    cases o with
    | some c =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    | none =>
      rcases bind_eq_ok h with ⟨b1, _, h⟩
      rcases bind_eq_ok h with ⟨s, hs, h⟩
      cases s with
      | inr p =>
        cases Result.ok_injective h
        rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
        · rcases bind_eq_ok hs with ⟨b2, _, hs⟩
          rcases if_eq_ok_svb hs with ⟨_, hs⟩ | ⟨_, hs⟩
          · rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs)) with ⟨-, rfl⟩
            exact ⟨rfl, rfl, rfl⟩
          · cases Result.ok_injective hs
        · cases Result.ok_injective hs
      | inl _ =>
        rcases bind_eq_ok h with ⟨b2, _, h⟩
        rcases bind_eq_ok h with ⟨pRel, hrel, h⟩
        rcases pRel with ⟨self1, relocated⟩
        have h1 : self.names = self1.names ∧ self.levels = self1.levels ∧ self.exprs = self1.exprs := by
          rcases if_eq_ok_svb hrel with ⟨_, hrel⟩ | ⟨_, hrel⟩
          · rcases Prod.mk.inj (Result.ok_injective hrel) with ⟨rfl, -⟩
            exact ⟨rfl, rfl, rfl⟩
          · rcases bind_eq_ok hrel with ⟨⟨rel1, self2⟩, hmp, hrel⟩
            rcases Prod.mk.inj (Result.ok_injective hrel) with ⟨rfl, -⟩
            exact minted_prefix_index_maps_eq_svb hmp
        rcases bind_eq_ok h with ⟨⟨self2, exact⟩, hexact, h⟩
        have hself2 : self2 = self1 := by
          rcases if_eq_ok_svb hexact with ⟨_, hexact⟩ | ⟨_, hexact⟩
          · rcases bind_eq_ok hexact with ⟨b4, _, hexact⟩
            rcases if_eq_ok_svb hexact with ⟨_, hexact⟩ | ⟨_, hexact⟩
            · exact (Prod.mk.inj (Result.ok_injective hexact)).1.symm
            · rcases bind_eq_ok hexact with ⟨_, _, hexact⟩
              exact (Prod.mk.inj (Result.ok_injective hexact)).1.symm
          · exact (Prod.mk.inj (Result.ok_injective hexact)).1.symm
        rw [hself2] at h
        rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
          exact h1
        · rcases bind_eq_ok h with ⟨s1, hs1, h⟩
          have hs1_eq :
              match s1 with
              | .inl (self3, _) =>
                self1.names = self3.names ∧ self1.levels = self3.levels ∧ self1.exprs = self3.exprs
              | .inr (_, self3) =>
                self1.names = self3.names ∧ self1.levels = self3.levels ∧ self1.exprs = self3.exprs := by
            cases relocated with
            | none =>
              cases Result.ok_injective hs1
              exact ⟨rfl, rfl, rfl⟩
            | some candidate =>
              rcases bind_eq_ok hs1 with ⟨b4, _, hs1⟩
              rcases bind_eq_ok hs1 with ⟨s2, hs2, hs1⟩
              cases s2 with
              | inl mv =>
                cases Result.ok_injective hs1
                exact ⟨rfl, rfl, rfl⟩
              | inr p =>
                cases Result.ok_injective hs1
                rcases if_eq_ok_svb hs2 with ⟨_, hs2⟩ | ⟨_, hs2⟩
                · cases Result.ok_injective hs2
                · rcases bind_eq_ok hs2 with ⟨b5, _, hs2⟩
                  rcases if_eq_ok_svb hs2 with ⟨_, hs2⟩ | ⟨_, hs2⟩
                  · cases Result.ok_injective hs2
                  · rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
                    rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
                    rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
                    rcases bind_eq_ok hs2 with ⟨_, _, hs2⟩
                    rcases bind_eq_ok hs2 with ⟨self3, href, hs2⟩
                    rcases Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs2)) with ⟨-, rfl⟩
                    have href_eq := refresh_context_index_maps_eq_svb href
                    exact href_eq
          cases s1 with
          | inr p =>
            cases Result.ok_injective h
            exact ⟨h1.1.trans hs1_eq.1, h1.2.1.trans hs1_eq.2.1, h1.2.2.trans hs1_eq.2.2⟩
          | inl p =>
            rcases p with ⟨self3, relocated1⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨⟨marker, e⟩, _, h⟩
            rcases bind_eq_ok h with ⟨⟨i, copy⟩, hloop, h⟩
            have hloop_eq := view_declaration_name_loop_index_maps_eq_svb marker
              { self3 with env := e } 1#u32 i copy hloop
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨_, _, h⟩
            rcases bind_eq_ok h with ⟨self4, href, h⟩
            rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
            have href_eq := refresh_context_index_maps_eq_svb href
            exact ⟨(h1.1.trans hs1_eq.1).trans (hloop_eq.1.trans href_eq.1),
                   (h1.2.1.trans hs1_eq.2.1).trans (hloop_eq.2.1.trans href_eq.2.1),
                   (h1.2.2.trans hs1_eq.2.2).trans (hloop_eq.2.2.trans href_eq.2.2)⟩

/-- Unconditional index-map equality across `Kernel.parse.views.Input.replay_declaration_name`,
definitionally equal to `SessionIndexRollback.IndexMapsEq self self'`. -/
theorem parse_views_replay_declaration_name_index_maps_eq
    {self self' : Kernel.parse.Input} {n out : Std.U32}
    (h : Kernel.parse.views.Input.replay_declaration_name self n = .ok (out, self')) :
    self.names = self'.names ∧ self.levels = self'.levels ∧ self.exprs = self'.exprs := by
  unfold Kernel.parse.views.Input.replay_declaration_name at h
  exact view_declaration_name_index_maps_eq_svb h

/-- Unconditional index-map equality across
`Kernel.parse.views.Input.register_artifact_declaration`, definitionally equal to
`SessionIndexRollback.IndexMapsEq self self'`. -/
theorem parse_views_register_artifact_declaration_index_maps_eq
    {self self' : Kernel.parse.Input} {declName display : Std.U32}
    (h : Kernel.parse.views.Input.register_artifact_declaration self declName display = .ok self') :
    self.names = self'.names ∧ self.levels = self'.levels ∧ self.exprs = self'.exprs := by
  unfold Kernel.parse.views.Input.register_artifact_declaration at h
  rcases bind_eq_ok h with ⟨⟨b, mv⟩, _, h⟩
  rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
  · exact refresh_context_index_maps_eq_svb (self := { self with views := mv }) h
  · cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl⟩

/-- Transport `SessionArenaFlatOK` across an unchanged arena `base`. -/
theorem sessionArenaFlatOK_of_base_eq {T : Type _}
    {a a' : Kernel.verified_arena.Arena T}
    (hf : SessionArenaFlatOK a) (heq : a'.base = a.base) :
    SessionArenaFlatOK a' := by
  unfold SessionArenaFlatOK at hf ⊢
  rw [heq]
  exact hf

/-- Transport `SessionArenaBackingWF` across an unchanged arena `base`. -/
theorem sessionArenaBackingWF_of_base_eq {T : Type _}
    {a a' : Kernel.verified_arena.Arena T}
    (hb : SessionArenaBackingWF a) (heq : a'.base = a.base) :
    SessionArenaBackingWF a' := by
  unfold SessionArenaBackingWF at hb ⊢
  rw [heq]
  exact hb

private theorem parse_views_display_index_maps_eq_svb (self : Kernel.parse.Input) :
    ∀ n d self',
      Kernel.parse.views.Input.display self n = .ok (d, self') →
      self.names = self'.names ∧ self.levels = self'.levels ∧ self.exprs = self'.exprs := by
  partial_induct Kernel.parse.views.Input.display
  intro _ ih n d self' h
  rcases bind_eq_ok h with ⟨o, _, h⟩
  rcases bind_eq_ok h with ⟨o1, _, h⟩
  cases o1 with
  | some _ =>
    rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | none =>
    rcases bind_eq_ok h with ⟨nk, _, h⟩
    rcases bind_eq_ok h with ⟨nk1, _, h⟩
    cases nk1 with
    | Root =>
      rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    | Str pre s =>
      rcases bind_eq_ok h with ⟨⟨p, self1⟩, hrec, h⟩
      have h1 := ih pre p self1 hrec
      rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact h1
      · rcases bind_eq_ok h with ⟨_, _, h⟩
        rcases bind_eq_ok h with ⟨⟨_, e⟩, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact h1
    | Num pre i =>
      rcases bind_eq_ok h with ⟨⟨p, self1⟩, hrec, h⟩
      have h1 := ih pre p self1 hrec
      rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact h1
      · rcases bind_eq_ok h with ⟨⟨_, e⟩, _, h⟩
        rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
        exact h1

/-- Unconditional index-map equality across `Kernel.parse.views.Input.display_name`,
definitionally equal to `SessionIndexRollback.IndexMapsEq self self'`. -/
theorem parse_views_display_name_index_maps_eq
    {self self' : Kernel.parse.Input} {n d : Std.U32}
    (h : Kernel.parse.views.Input.display_name self n = .ok (d, self')) :
    self.names = self'.names ∧ self.levels = self'.levels ∧ self.exprs = self'.exprs := by
  unfold Kernel.parse.views.Input.display_name at h
  rcases bind_eq_ok h with ⟨_, _, h⟩
  rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases Prod.mk.inj (Result.ok_injective h) with ⟨-, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    · exact parse_views_display_index_maps_eq_svb self n d self' h
  · exact parse_views_display_index_maps_eq_svb self n d self' h

private theorem parse_views_register_installed_loop0_index_maps_eq_svb (types : Slice Std.U32) :
    ∀ self installed i self' installed' i',
      Kernel.parse.views.Input.register_installed_loop0 types self installed i =
        .ok (self', installed', i') →
      self.names = self'.names ∧ self.levels = self'.levels ∧ self.exprs = self'.exprs := by
  partial_induct Kernel.parse.views.Input.register_installed_loop0
  intro _ ih self installed i self' installed' i' h
  rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, e⟩, _, h⟩
    rcases bind_eq_ok h with ⟨installed1, _, h⟩
    rcases bind_eq_ok h with ⟨i4, _, h⟩
    exact ih { self with env := e } installed1 i4 self' installed' i' h
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, -⟩
    exact ⟨rfl, rfl, rfl⟩

private theorem parse_views_register_installed_loop1_index_maps_eq_svb
    (i1 : Std.Usize) (first first1 : Std.U32) (nested : Std.Usize) :
    ∀ inp installed k inp' installed',
      Kernel.parse.views.Input.register_installed_loop1 inp installed i1 first first1 nested k =
        .ok (inp', installed') →
      inp.names = inp'.names ∧ inp.levels = inp'.levels ∧ inp.exprs = inp'.exprs := by
  partial_induct Kernel.parse.views.Input.register_installed_loop1
  intro _ ih inp installed k inp' installed' h
  rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨k1, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, e⟩, _, h⟩
    rcases bind_eq_ok h with ⟨installed1, _, h⟩
    exact ih { inp with env := e } installed1 k1 inp' installed' h
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, -⟩
    exact ⟨rfl, rfl, rfl⟩

private theorem parse_views_register_installed_loop2_index_maps_eq_svb
    (installed : alloc.vec.Vec Std.U32) :
    ∀ self changed i self' changed',
      Kernel.parse.views.Input.register_installed_loop2 self installed changed i =
        .ok (self', changed') →
      self.names = self'.names ∧ self.levels = self'.levels ∧ self.exprs = self'.exprs := by
  partial_induct Kernel.parse.views.Input.register_installed_loop2
  intro _ ih self changed i self' changed' h
  rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases bind_eq_ok h with ⟨_, _, h⟩
    rcases bind_eq_ok h with ⟨i2, _, h⟩
    rcases bind_eq_ok h with ⟨⟨_, self1⟩, hdn, h⟩
    have h1 := parse_views_display_name_index_maps_eq hdn
    rcases bind_eq_ok h with ⟨⟨b, mv⟩, _, h⟩
    have h2 := ih { self1 with views := mv } (changed || b) i2 self' changed' h
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  · rcases Prod.mk.inj (Result.ok_injective h) with ⟨rfl, -⟩
    exact ⟨rfl, rfl, rfl⟩

/-- Unconditional index-map equality across `Kernel.parse.views.Input.register_installed`,
definitionally equal to `SessionIndexRollback.IndexMapsEq self self'`. -/
theorem parse_views_register_installed_index_maps_eq
    {self self' : Kernel.parse.Input} {names types : Slice Std.U32}
    (h : Kernel.parse.views.Input.register_installed self names types = .ok self') :
    self.names = self'.names ∧ self.levels = self'.levels ∧ self.exprs = self'.exprs := by
  unfold Kernel.parse.views.Input.register_installed at h
  rcases bind_eq_ok h with ⟨installed, _, h⟩
  rcases bind_eq_ok h with ⟨⟨self1, installed1, i⟩, hloop0, h⟩
  have h1 := parse_views_register_installed_loop0_index_maps_eq_svb types self installed 0#usize
    self1 installed1 i hloop0
  rcases bind_eq_ok h with ⟨o, _, h⟩
  rcases bind_eq_ok h with ⟨⟨self2, installed2⟩, hstep2, h⟩
  have h2 : self1.names = self2.names ∧ self1.levels = self2.levels ∧ self1.exprs = self2.exprs := by
    cases o with
    | none =>
      rcases Prod.mk.inj (Result.ok_injective hstep2) with ⟨rfl, -⟩
      exact ⟨rfl, rfl, rfl⟩
    | some first =>
      rcases bind_eq_ok hstep2 with ⟨r, _, hstep2⟩
      cases r with
      | Err _ => simp at hstep2
      | Ok d =>
        cases hd : d.kind with
        | Inductive _ _ _ _ _ nested _ _ _ =>
          simp only [hd] at hstep2
          exact parse_views_register_installed_loop1_index_maps_eq_svb i first first nested
            self1 installed1 0#usize self2 installed2 hstep2
        | _ => simp only [hd] at hstep2; simp at hstep2
  rcases bind_eq_ok h with ⟨⟨self3, changed⟩, hloop2, h⟩
  have h3 := parse_views_register_installed_loop2_index_maps_eq_svb installed2 self2 false 0#usize
    self3 changed hloop2
  rcases bind_eq_ok h with ⟨self4, hstep4, h⟩
  have h4 : self3.names = self4.names ∧ self3.levels = self4.levels ∧ self3.exprs = self4.exprs := by
    rcases if_eq_ok_svb hstep4 with ⟨_, hstep4⟩ | ⟨_, hstep4⟩
    · exact refresh_context_index_maps_eq_svb hstep4
    · cases Result.ok_injective hstep4
      exact ⟨rfl, rfl, rfl⟩
  rcases bind_eq_ok h with ⟨_, _, h⟩
  have h5 : self4.names = self'.names ∧ self4.levels = self'.levels ∧ self4.exprs = self'.exprs := by
    rcases if_eq_ok_svb h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases bind_eq_ok h with ⟨_, _, h⟩
      cases Result.ok_injective h
      exact ⟨rfl, rfl, rfl⟩
    · cases Result.ok_injective h
      exact ⟨rfl, rfl, rfl⟩
  exact ⟨(((h1.1.trans h2.1).trans h3.1).trans h4.1).trans h5.1,
         (((h1.2.1.trans h2.2.1).trans h3.2.1).trans h4.2.1).trans h5.2.1,
         (((h1.2.2.trans h2.2.2).trans h3.2.2).trans h4.2.2).trans h5.2.2⟩

end LeapRefinement.Reader
