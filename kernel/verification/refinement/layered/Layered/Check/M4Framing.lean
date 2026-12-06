import Layered.Check.EntryPointsSoundness
import Layered.Check.M2EnvJournaled
import Layered.Check.NdjsonCouple
import Layered.Check.MapSpec

/-!
# M4 Part I (Step 2): View-Parameterized Coupling (`M4InputCoupled`) and Entry-Point Framing

Implements Step 2 of `ideas/m4-entry-points-and-footprint.md` Part I:

1. **View-parameterized coupling (`M4Target`, `M4InputCoupled`):** generalizes `M1InputCoupled`
   with:
   - explicit root-input tracking (`inp.root = T.isRoot`),
   - `EffectiveCtx` (handling `context_reset = true` after masked entries, ownership updates,
     and rollbacks where `Input::context` mints a fresh generation),
   - clean unpoisoned (`transaction_failed = false`) vs. poisoned (`transaction_failed = true`)
     coverage split (`settled_coverage`, `poisoned_retained_coverage`, `poisoned_of_clean_extend`),
   - high-fidelity partial-axiom mask coherence (`PartialMaskCoherent`: exact axiom kind,
     original signature, cleared `partial`/identity, requested import owner, and pairwise-distinct
     saved names),
   - active-view routing and scoped resolution (`ViewVisible`, `ViewRoutingCoherent` for both
     `current = none` and `current = some _`, `PhysicalBindingTable` / `BindingTableAtView`,
     `viewScopedWorld` / `viewScopedBinding`, `input_spelling_iff`,
     `live_vs_scoped_spelling_agree`, and `worldAgreesC_view_scoped`), and
   - real structural fingerprint cache validity (`ConstantFp`, `NameFp`, `LevelFp`, `ExprFp`,
     `FingerprintsValidFor` with elimination and determinism lemmas).
   Proves bidirectional bridges `M4InputCoupled.toM1` / `M4InputCoupled.ofM1`.
2. **Root inputs & publication/read refusal:** `input_new_root_sound`, `input_into_root_sound`,
   `input_is_root_spec`, `ensure_publishes_root_err`, `ensure_publishes_nonroot_ok`,
   `ensure_reads_root_err`, `ensure_reads_nonroot_ok`.
3. **Pure physical & view inspections:** `get_decl_spec`, `name_key_spec`, `name_text_spec`,
   `name_count_spec`, `get_level_spec`, `get_node_spec`, `term_counts_spec`, `count_spec`,
   `visible_constant_empty_local`, `visible_constant_spec`, `declared_spec`,
   `view_generation_spec`.
4. **Memory release (`take_large_checking_release`, `release_checking_memory`):**
   - `take_large_checking_release_coupled`: frames every coupled field and preserves
     `M4InputCoupled`, `M1InputCoupled`, `WorldAgreesC`, and `EnvJournaled`.
   - `trim_decoded_pages_mapped` (for mapped or unpacked inputs under `ArcGetMutLaw` + `PagesTrimLaw`:
     preserves every decoded arena/map lookup and `FingerprintsAgree`) and
     `trim_decoded_pages_unpacked` (exact identity `inp' = inp` on unpacked `flat = none` bases
     with zero `PagesTrimLaw` premise).
   - `release_checking_memory_coupled_mapped` and `release_checking_memory_coupled`: exact refusal
     when poisoned or with pending/queued work; on `.Ok ()` clears ONLY `inp.stores` (leaving
     `inp.checks` untouched), preserving decoded lookups on mapped bases and full
     `M4InputCoupled` / `M1InputCoupled` / `WorldAgreesC` / `EnvJournaled` on unpacked bases.
5. **Structural fingerprints (`fingerprint_of`, `forget_fingerprints`):**
   - `fingerprint_of_coupled`: frames every field except `fingerprints` on BOTH `.Ok` and `.Err`,
     preserves real structural `FingerprintsValidFor`, proves `r = .Ok h → ExprFp inp' e h`
     (actual structural hash correctness), and preserves `M4InputCoupled`, `M1InputCoupled`,
     `WorldAgreesC`, and `EnvJournaled`.
   - `forget_fingerprints_coupled`: resets `fingerprints` to default and preserves all invariants.
6. **View metadata & display/routing framing:**
   - `name_native_module_coupled`, `base_modules_coupled` (preserving `M4InputCoupled` on BOTH
     `.Ok ()` AND `.Err e` via exact `views.identities` push/pop undo!), `base_owner_coupled`,
   - `display_name_coupled`, `view_declaration_name_coupled`, and `declaration_name_coupled`
     (preserving `NameTablesOK`, `EnvOK`, `EnvJournaled`, `FingerprintsValidFor`, active-view
     `ViewRoutingCoherent`, `M4InputCoupled`, and `WorldAgreesC`).
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes lookupDeclInMap)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

/-! ### 1. Storage Helpers, `M4Target`, Structural Fingerprints, View Routing, and `M4InputCoupled` -/

/-- Shorthand for `storage.Map.get` on `U32 → U32` maps (`views.{local, minted, owner, ...}`). -/
noncomputable abbrev mapGetU32 (m : storage.Map U32 U32) (k : U32) : Result (Option U32) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) m k

/-- Shorthand for `storage.Map.get` on `U32 → Vec U32` maps (`views.copies`). -/
noncomputable abbrev mapGetU32Vec (m : storage.Map U32 (alloc.vec.Vec U32)) (k : U32) :
    Result (Option (alloc.vec.Vec U32)) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) m k

/-- Shorthand for `storage.Map.impl.len` on `U32 → U32` maps. -/
noncomputable abbrev mapLenU32 (m : storage.Map U32 U32) : Result Usize :=
  storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash m

theorem map_default_len_zero {m : storage.Map U32 U32}
    (h : storage.Map.Insts.CoreDefaultDefault.default U32 U32 = Result.ok m) :
    mapLenU32 m = Result.ok 0#usize := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold mapLenU32 storage.Map.impl.len
  simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte]
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, -, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  rfl

theorem map_default_get_none {m : storage.Map U32 U32}
    (h : storage.Map.Insts.CoreDefaultDefault.default U32 U32 = Result.ok m) (k : U32) :
    mapGetU32 m k = Result.ok none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, -, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  unfold mapGetU32 storage.Map.get
  rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) _ lawfulEq_u32]
  simp [FiniteMap.empty, core.option.Option.is_none]

theorem map_default_flat_none {K V : Type} {m : storage.Map K V}
    (h : storage.Map.Insts.CoreDefaultDefault.default K V = Result.ok m) :
    m.flat = none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

theorem map_insert_flat {K V : Type}
    {hH : core.hash.Hash K} {hE : core.cmp.Eq K} {hSH : storage.StableHash K}
    {hC : core.clone.Clone K} {m m' : storage.Map K V} {k : K} {v : V}
    (h : storage.Map.insert hH hE hSH hC m k v = Result.ok m') :
    m'.flat = m.flat := by
  unfold storage.Map.insert at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr m1 =>
    cases Result.ok_injective h
    cases h1 : core.option.Option.is_none m.flat <;>
      cases h2 : core.option.Option.is_none m.undo <;>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hs
    · cases Result.ok_injective hs
    · cases Result.ok_injective hs
    · cases Result.ok_injective hs
    · obtain ⟨⟨_, _⟩, _, hs⟩ := bind_eq_ok hs
      cases Sum.inr.inj (Result.ok_injective hs)
      rfl
  | inl _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨u, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    cases u with
    | none => cases Result.ok_injective h; rfl
    | some _ =>
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rfl

private theorem lawfulEq_U32 : LawfulEq core.cmp.EqU32 := fun a b => by
  simp [core.cmp.impls.PartialEqU32.eq, liftFun2]

private theorem lawfulKey_U32 : LawfulKey core.cmp.EqU32 core.clone.CloneU32 :=
  ⟨lawfulEq_U32, fun _ => rfl⟩

theorem mapLenU32_total (m : storage.Map U32 U32) :
    ∃ n, mapLenU32 m = Result.ok n := by
  unfold mapLenU32 storage.Map.impl.len
  cases hf : m.flat with
  | none =>
    simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte,
      std.collections.hash.map.HashMap.len]
    exact ⟨_, rfl⟩
  | some _ =>
    simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
    exact ⟨m.len, rfl⟩

theorem mapGetU32_total_of_flat_none {m : storage.Map U32 U32}
    (hflat : m.flat = none) (k : U32) :
    ∃ o, mapGetU32 m k = Result.ok o := by
  unfold mapGetU32 storage.Map.get
  rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
    U32.Insts.CoreHashHash lawfulEq_U32 m.«local» k, bind_ok]
  cases ((m.«local».contents.entries.find? (fun p => decide (id p.1 = k))).map Prod.snd) with
  | none => exact ⟨none, by simp [hflat, core.option.Option.is_none]⟩
  | some v => exact ⟨some v, rfl⟩

theorem vec_push_val_eq_m4 {T : Type} {v v' : alloc.vec.Vec T} {x : T}
    (h : alloc.vec.Vec.push v x = Result.ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

theorem vec_push_pop_pair {T : Type} {v v1 v2 : alloc.vec.Vec T} {x : T} {o : Option T}
    (hpush : alloc.vec.Vec.push v x = Result.ok v1)
    (hpop : alloc.vec.Vec.pop alloc.alloc.Global v1 = Result.ok (o, v2)) :
    o = some x ∧ v2 = v := by
  have hv1 := vec_push_val_eq_m4 hpush
  unfold alloc.vec.Vec.pop at hpop
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpop)
  refine ⟨by rw [hv1, List.getLast?_concat], ?_⟩
  cases v with | mk vals =>
  simp [hv1]

theorem usize_add1_sub1 {a b c : Usize}
    (h1 : a + 1#usize = Result.ok b) (h2 : b - 1#usize = Result.ok c) : c = a := by
  have ha : UScalar.add a 1#usize = Result.ok b := h1
  have hs : UScalar.sub b 1#usize = Result.ok c := h2
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at ha
  unfold UScalar.sub at hs
  split at ha
  · simp only [Result.ofOption] at ha
    split at hs
    · simp at hs
    · apply UScalar.eq_of_val_eq
      have h1' := congrArg UScalar.val (Result.ok_injective ha)
      have h2' := congrArg UScalar.val (Result.ok_injective hs)
      rw [UScalar.ofNatCore_val_eq] at h1'
      simp only [UScalar.val] at h1' h2' ⊢
      have hlt : b.bv.toNat - 1#usize.bv.toNat < 2 ^ UScalarTy.Usize.numBits :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.bv.isLt
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h2'
      have h1val : (1#usize : Usize).bv.toNat = 1 := rfl
      simp only [h1val] at h1' h2'
      rw [← h2', ← h1']
      exact Nat.add_sub_cancel a.bv.toNat 1
  · simp at ha

private theorem slice_get_append_some_m4 {T : Type} {xs : List T} {x v : T} {i : Nat}
    (h : xs[i]? = some v) : (xs ++ [x])[i]? = some v := by
  have hlt : i < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
    cases h
  rw [List.getElem?_append_left hlt]; exact h

private theorem slice_index_get_eq_m4 {T : Type} (v : alloc.vec.Vec T) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) (alloc.vec.Vec.deref v) i =
      Result.ok (v.val[i.val]?) := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    alloc.vec.Vec.deref
  simp

theorem base_push_get_mono {T : Type} {b b' : storage.Base T} {x v : T} {i : Usize}
    (hpush : storage.Base.push b x = Result.ok b')
    (hget : storage.Base.get b i = Result.ok (some v)) :
    storage.Base.get b' i = Result.ok (some v) := by
  unfold storage.Base.push at hpush
  cases hf : b.flat with
  | none =>
    rw [hf] at hpush
    obtain ⟨v1, hv1, hpush⟩ := bind_eq_ok hpush
    obtain ⟨_, _, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    have hv1Eq := vec_push_val_eq_m4 hv1
    unfold storage.Base.get at hget ⊢
    dsimp only at hget ⊢
    rw [slice_index_get_eq_m4, bind_ok] at hget ⊢
    cases hg : b.values.val[i.val]? with
    | none =>
      rw [hg, hf] at hget; simp [core.option.Option.is_none] at hget
    | some y =>
      rw [hg] at hget; cases Option.some.inj (Result.ok_injective hget)
      rw [hv1Eq, slice_get_append_some_m4 hg]
  | some fl =>
    rw [hf] at hpush
    obtain ⟨v1, hv1, hpush⟩ := bind_eq_ok hpush
    obtain ⟨_, _, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    have hv1Eq := vec_push_val_eq_m4 hv1
    unfold storage.Base.get at hget ⊢
    dsimp only at hget ⊢
    rw [slice_index_get_eq_m4, bind_ok] at hget ⊢
    cases hg : b.values.val[i.val]? with
    | some y =>
      rw [hg] at hget; exact hget
    | none =>
      rw [hg, hf] at hget
      simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte] at hget ⊢
      unfold storage.Base.get_packed at hget ⊢
      rw [hf] at hget
      simp only [core.option.Option.as_ref, bind_ok] at hget ⊢
      split at hget
      · rename_i hge
        simp only [hge, ↓reduceIte]
        obtain ⟨i1, hi1, hget⟩ := bind_eq_ok hget
        rw [hi1, bind_ok]
        rw [slice_index_get_eq_m4] at hget ⊢
        have hg2 : fl.tail.val[i1.val]? = some v := Result.ok_injective hget
        rw [hv1Eq, slice_get_append_some_m4 hg2]
      · rename_i hge
        simp only [hge, ↓reduceIte]
        exact hget

theorem base_push_index_mono {T : Type} {b b' : storage.Base T} {x v : T} {i : Usize}
    (hpush : storage.Base.push b x = Result.ok b')
    (hidx : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index b i = Result.ok v) :
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index b' i = Result.ok v := by
  unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index at hidx ⊢
  obtain ⟨o, ho, hidx⟩ := bind_eq_ok hidx
  cases o with
  | none => simp [core.option.Option.expect] at hidx
  | some y =>
    cases Result.ok_injective hidx
    rw [base_push_get_mono hpush ho, bind_ok]
    rfl

/-- Well-formed length invariant on `storage.Base T`: `len` equals `values.len` (when `flat = none`)
or `sealed_len + tail.len` with empty `values` (when `flat = some f`). -/
def BaseLenWF {T : Type} (b : storage.Base T) : Prop :=
  match b.flat with
  | none => b.len.val = b.values.val.length
  | some f => b.values.val = [] ∧ b.len.val = f.sealed_len.val + f.tail.val.length

/-- Append-only extension relation on `storage.Base T`: `b` extends `b₀` by pushing elements,
so `storage.Base.truncate b b₀.len` restores `b₀` verbatim. -/
def BaseExtends {T : Type} (b₀ b : storage.Base T) : Prop :=
  BaseLenWF b₀ ∧ BaseLenWF b ∧ b₀.len.val ≤ b.len.val ∧
  match b₀.flat, b.flat with
  | none, none => b₀.values.val <+: b.values.val
  | some f₀, some f =>
    f.sealed_len = f₀.sealed_len ∧ f.prefix_len = f₀.prefix_len ∧
    f.pages = f₀.pages ∧ f.chunks = f₀.chunks ∧ f₀.tail.val <+: f.tail.val
  | _, _ => False

theorem BaseLenWF.default {T : Type} {b : storage.Base T}
    (h : storage.Base.Insts.CoreDefaultDefault.default T = Result.ok b) : BaseLenWF b := by
  unfold storage.Base.Insts.CoreDefaultDefault.default storage.Base.new at h
  cases Result.ok_injective h
  rfl

theorem BaseExtends.refl {T : Type} {b : storage.Base T} (hwf : BaseLenWF b) : BaseExtends b b := by
  refine ⟨hwf, hwf, Nat.le_refl _, ?_⟩
  cases b.flat with
  | none => exact List.prefix_refl _
  | some _ => exact ⟨rfl, rfl, rfl, rfl, List.prefix_refl _⟩

theorem BaseExtends.trans {T : Type} {a b c : storage.Base T}
    (h1 : BaseExtends a b) (h2 : BaseExtends b c) : BaseExtends a c := by
  obtain ⟨ha, hb, hle1, hm1⟩ := h1
  obtain ⟨_, hc, hle2, hm2⟩ := h2
  refine ⟨ha, hc, Nat.le_trans hle1 hle2, ?_⟩
  cases hfa : a.flat <;> cases hfb : b.flat <;> cases hfc : c.flat <;>
    simp only [hfa, hfb, hfc] at hm1 hm2 ⊢
  · exact hm1.trans hm2
  · exact ⟨hm2.1.trans hm1.1, hm2.2.1.trans hm1.2.1, hm2.2.2.1.trans hm1.2.2.1,
      hm2.2.2.2.1.trans hm1.2.2.2.1, hm1.2.2.2.2.trans hm2.2.2.2.2⟩

theorem base_push_extends_and_index {T : Type} {b b' : storage.Base T} {x : T}
    (hwf : BaseLenWF b) (hpush : storage.Base.push b x = Result.ok b') :
    BaseExtends b b' ∧
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index b' b.len = Result.ok x := by
  unfold storage.Base.push at hpush
  cases hf : b.flat with
  | none =>
    rw [hf] at hpush
    obtain ⟨v1, hv1, hpush⟩ := bind_eq_ok hpush
    obtain ⟨len1, hlen1, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    have hv1Val := vec_push_val_eq_m4 hv1
    have hlenVal : len1.val = b.len.val + 1 := by
      have ha := UScalar.add_equiv b.len 1#usize
      have h1 : (1#usize).val = 1 := rfl
      rw [hlen1] at ha; simp only [Result.match.ok] at ha; omega
    have hwf0 : b.len.val = b.values.val.length := by simpa [BaseLenWF, hf] using hwf
    have hwf' : BaseLenWF { values := v1, len := len1, flat := none } := by
      simp [BaseLenWF, hlenVal, hv1Val, hwf0]
    refine ⟨⟨hwf, hwf', by dsimp only; omega, by simp [hf, hv1Val]⟩, ?_⟩
    unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index storage.Base.get
      core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    dsimp only [alloc.vec.Vec.deref]
    have hget : v1.val[b.len.val]? = some x := by rw [hv1Val, hwf0]; simp
    simp [hget, core.option.Option.expect]
  | some fl =>
    rw [hf] at hpush
    obtain ⟨v1, hv1, hpush⟩ := bind_eq_ok hpush
    obtain ⟨len1, hlen1, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    have hv1Val := vec_push_val_eq_m4 hv1
    have hlenVal : len1.val = b.len.val + 1 := by
      have ha := UScalar.add_equiv b.len 1#usize
      have h1 : (1#usize).val = 1 := rfl
      rw [hlen1] at ha; simp only [Result.match.ok] at ha; omega
    have hwf0 : b.values.val = [] ∧ b.len.val = fl.sealed_len.val + fl.tail.val.length := by
      simpa [BaseLenWF, hf] using hwf
    have hwf' : BaseLenWF { b with len := len1, flat := some { fl with tail := v1 } } := by
      simp [BaseLenWF, hwf0.1, hlenVal, hv1Val, hwf0.2, Nat.add_assoc]
    refine ⟨⟨hwf, hwf', by dsimp only; omega, by simp [hf, hv1Val]⟩, ?_⟩
    unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index storage.Base.get
    have hNilGet : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T)
        (alloc.vec.Vec.deref b.values) b.len = Result.ok none := by
      unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
      dsimp only [alloc.vec.Vec.deref]
      simp [hwf0.1]
    dsimp only
    rw [hNilGet]
    simp only [bind_ok, core.option.Option.is_none, Option.isNone,
      Bool.false_eq_true, ↓reduceIte]
    unfold storage.Base.get_packed core.option.Option.as_ref
    dsimp only
    have hge : b.len ≥ fl.sealed_len := by scalar_tac
    simp only [hge, ↓reduceIte, bind_ok]
    have hsub : ∃ idx, b.len - fl.sealed_len = Result.ok idx ∧ idx.val = b.len.val - fl.sealed_len.val := by
      change ∃ idx, UScalar.sub b.len fl.sealed_len = Result.ok idx ∧ idx.val = b.len.val - fl.sealed_len.val
      unfold UScalar.sub
      have hge' : ¬ b.len.val < fl.sealed_len.val := by omega
      simp only [hge', ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      change (BitVec.ofNat UScalarTy.Usize.numBits (b.len.val - fl.sealed_len.val)).toNat = _
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := b.len.hBounds; omega)
    obtain ⟨idx, hsub, hidxVal⟩ := hsub
    rw [hsub, bind_ok]
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    dsimp only [alloc.vec.Vec.deref]
    have hget : v1.val[idx.val]? = some x := by
      rw [hidxVal, hwf0.2, Nat.add_sub_cancel_left, hv1Val]; simp
    simp [hget, core.option.Option.expect]

theorem base_truncate_restore {T : Type} {b₀ b b' : storage.Base T}
    (hext : BaseExtends b₀ b)
    (htr : storage.Base.truncate b b₀.len = Result.ok b') :
    b' = b₀ := by
  obtain ⟨hwf0, hwf, hle, hm⟩ := hext
  unfold storage.Base.truncate at htr
  cases hf0 : b₀.flat <;> cases hf : b.flat <;> simp only [hf0, hf] at hm htr
  · cases hm with | intro suf hsuf =>
    obtain ⟨v1, hv1, htr⟩ := bind_eq_ok htr
    simp only [lift, bind_ok] at htr
    cases Result.ok_injective htr
    have hwf0' : b₀.len.val = b₀.values.val.length := by simpa [BaseLenWF, hf0] using hwf0
    have hvEq : v1 = b₀.values := by
      unfold alloc.vec.Vec.truncate at hv1
      cases Result.ok_injective hv1
      apply alloc.vec.Vec.ext
      simp only [alloc.vec.Vec.from_val]
      rw [← hsuf, hwf0', List.take_left]
    have hmin : core.cmp.impls.OrdUsize.min b.len b₀.len = b₀.len := by
      unfold core.cmp.impls.OrdUsize.min
      apply UScalar.eq_of_val_eq
      by_cases hlt : b₀.len < b.len
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have : b₀.len.val ≥ b.len.val := by scalar_tac
        omega
    cases b₀; simp only at hf0 hvEq hmin ⊢; subst hf0; simp [hvEq, hmin]
  · rename_i f₀ f
    obtain ⟨hs, hp, hpg, hch, ⟨suf, hsuf⟩⟩ := hm
    have hwf0' : b₀.values.val = [] ∧ b₀.len.val = f₀.sealed_len.val + f₀.tail.val.length := by
      simpa [BaseLenWF, hf0] using hwf0
    have hwf' : b.values.val = [] ∧ b.len.val = f.sealed_len.val + f.tail.val.length := by
      simpa [BaseLenWF, hf] using hwf
    simp only [lift, bind_ok] at htr
    obtain ⟨i, hi, htr⟩ := bind_eq_ok htr
    obtain ⟨v1, hv1, htr⟩ := bind_eq_ok htr
    cases Result.ok_injective htr
    have hiVal : i.val = f₀.tail.val.length := by
      have hsp := Usize.checked_sub_bv_spec b₀.len f.sealed_len
      cases hcs : Usize.checked_sub b₀.len f.sealed_len with
      | none => rw [hcs] at hsp; rw [hs] at hsp; omega
      | some z =>
        rw [hcs] at hsp hi
        unfold core.option.Option.expect ofOption at hi
        cases Result.ok_injective hi
        rw [hs] at hsp; omega
    have hvEq : v1 = f₀.tail := by
      unfold alloc.vec.Vec.truncate at hv1
      cases Result.ok_injective hv1
      apply alloc.vec.Vec.ext
      simp only [alloc.vec.Vec.from_val]
      rw [← hsuf, hiVal, List.take_left]
    have hmin : core.cmp.impls.OrdUsize.min b.len b₀.len = b₀.len := by
      unfold core.cmp.impls.OrdUsize.min
      apply UScalar.eq_of_val_eq
      by_cases hlt : b₀.len < b.len
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have : b₀.len.val ≥ b.len.val := by scalar_tac
        omega
    have hvalEq : b.values = b₀.values := by
      apply alloc.vec.Vec.ext; rw [hwf'.1, hwf0'.1]
    have hfEq : ({ f with tail := v1 } : storage.Flat T) = f₀ := by
      cases f; cases f₀; simp only at hs hp hpg hch hvEq ⊢; subst hs hp hpg hch hvEq; rfl
    cases b₀; simp only at hf0 hvalEq hmin hfEq ⊢; subst hf0; rw [hvalEq, hmin, hfEq]

theorem base_push_pop_eq {T : Type} {b b1 b2 : storage.Base T} {x : T} {o : Option T}
    (hpush : storage.Base.push b x = Result.ok b1)
    (hpop : storage.Base.pop b1 = Result.ok (o, b2)) :
    b2 = b := by
  unfold storage.Base.push at hpush
  cases hf : b.flat with
  | none =>
    rw [hf] at hpush
    obtain ⟨v1, hv1, hpush⟩ := bind_eq_ok hpush
    obtain ⟨len1, hlen1, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    unfold storage.Base.pop at hpop
    dsimp only at hpop
    obtain ⟨⟨v2, val2, o2⟩, hpop1, hpop⟩ := bind_eq_ok hpop
    obtain ⟨⟨val2', v2'⟩, hvp, hpop1⟩ := bind_eq_ok hpop1
    obtain ⟨rfl, h12⟩ := Prod.mk.inj (Result.ok_injective hpop1)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h12
    obtain ⟨rfl, rfl⟩ := vec_push_pop_pair hv1 hvp
    simp only [Aeneas.Std.uncurry_apply_pair, core.option.Option.is_some] at hpop
    obtain ⟨len2, hlen2, hpop⟩ := bind_eq_ok hpop
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hpop)
    have hle : len2 = b.len := usize_add1_sub1 hlen1 hlen2
    subst hle; cases b; simp only at hf; subst hf; rfl
  | some fl =>
    rw [hf] at hpush
    obtain ⟨v1, hv1, hpush⟩ := bind_eq_ok hpush
    obtain ⟨len1, hlen1, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    unfold storage.Base.pop at hpop
    dsimp only at hpop
    obtain ⟨⟨v2, val2, o2⟩, hpop1, hpop⟩ := bind_eq_ok hpop
    obtain ⟨fl2, hfl2, hpop1⟩ := bind_eq_ok hpop1
    have hfl2Eq : fl2 = { fl with tail := v1 } := by
      obtain ⟨_, _, hfl2⟩ := bind_eq_ok hfl2
      split at hfl2 <;> exact (Result.ok_injective hfl2).symm
    subst hfl2Eq
    obtain ⟨⟨val2', v2'⟩, hvp, hpop1⟩ := bind_eq_ok hpop1
    obtain ⟨rfl, h12⟩ := Prod.mk.inj (Result.ok_injective hpop1)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h12
    obtain ⟨rfl, rfl⟩ := vec_push_pop_pair hv1 hvp
    simp only [Aeneas.Std.uncurry_apply_pair, core.option.Option.is_some] at hpop
    obtain ⟨len2, hlen2, hpop⟩ := bind_eq_ok hpop
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hpop)
    have hle : len2 = b.len := usize_add1_sub1 hlen1 hlen2
    subst hle; cases b; simp only at hf; subst hf; rfl

/-- Pure logical target data paired with a Rust `parse.Input` across M4 operations.
Extends `M1Target` with the permanent `isRoot` flag (no `Prop`-valued fields). -/
structure M4Target where
  base : M1Target
  isRoot : Bool

/-- Initial M4 logical target for `parse.Input.new` (`isRoot = false`). -/
def M4Target.init (K₀ : U32 → Prop) : M4Target where
  base := M1Target.init K₀
  isRoot := false

/-- Initial M4 logical target for `parse.Input.new_root` (`isRoot = true`). -/
def M4Target.initRoot (K₀ : U32 → Prop) : M4Target where
  base := M1Target.init K₀
  isRoot := true

/-- Lift an `M1Target` to an `M4Target` with an explicit root flag. -/
def M4Target.ofM1 (T : M1Target) (isRoot : Bool) : M4Target where
  base := T
  isRoot := isRoot

/-- Materialize the `LogicalWorld` of `T : M4Target` against `inp`'s live arenas. -/
noncomputable abbrev M4Target.toLogicalWorld (T : M4Target) (inp : parse.Input) (hE : EnvWF T.base.E) :
    LogicalWorld :=
  T.base.toLogicalWorld inp hE

/-- Materialize the `CheckedWorld` of `T : M4Target` pinned to `inp.context`. -/
noncomputable abbrev M4Target.toCheckedWorld (T : M4Target) (inp : parse.Input) (hE : EnvWF T.base.E) :
    CheckedWorld :=
  T.base.toCheckedWorld inp hE

/-! #### Structural Fingerprint Specifications (`ConstantFp`, `NameFp`, `LevelFp`, `ExprFp`) -/

/-- Pure lookup in a `U32 → U128` `FxHashMap`. -/
def fxGetU32 (m : std.collections.hash.map.HashMap U32 U128 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (k : U32) : Option U128 :=
  (m.contents.entries.find? (fun p => decide (p.1 = k))).map Prod.snd

/-- Exact structural fingerprint of a constant's `declaration_identity`
(`declaration/identical.rs:201-215`). -/
def ConstantFp (inp : parse.Input) (n : U32) (h : U128) : Prop :=
  ∃ di : parse.DeclarationIdentity,
    parse.views.Input.declaration_identity inp n = Result.ok (some di) ∧
    match di.module with
    | .Native module =>
      (do
        let i ← declaration.identical.absorb declaration.identical.SEED 40#u64
        let s ← core.str.Str.as_bytes module
        let h0 ← declaration.identical.absorb_bytes i s
        let i1 ← lift (UScalar.cast .U64 di.row)
        declaration.identical.absorb h0 i1) = Result.ok h
    | .Local slot =>
      (do
        let i ← declaration.identical.absorb declaration.identical.SEED 41#u64
        let i1 ← lift (UScalar.cast .U64 slot)
        let h0 ← declaration.identical.absorb i i1
        let i2 ← lift (UScalar.cast .U64 di.row)
        declaration.identical.absorb h0 i2) = Result.ok h

/-- Exact structural fingerprint of a universe-parameter `Name` by its `NameKey` components
(`declaration/identical.rs:217-243`). -/
inductive NameFp (ev : env.Environment) : U32 → U128 → Prop where
  | root {n h} :
      env.Environment.name_key ev n = Result.ok .Root →
      declaration.identical.absorb declaration.identical.SEED 30#u64 = Result.ok h →
      NameFp ev n h
  | str {n p s hp h} :
      env.Environment.name_key ev n = Result.ok (.Str p s) →
      NameFp ev p hp →
      (do
        let i ← declaration.identical.absorb declaration.identical.SEED 31#u64
        let i2 ← declaration.identical.absorb_wide i hp
        let s3 ← lift (alloc.sync.Arc.deref s)
        let s4 ← core.str.Str.as_bytes s3
        declaration.identical.absorb_bytes i2 s4) = Result.ok h →
      NameFp ev n h
  | num {n p k hp h} :
      env.Environment.name_key ev n = Result.ok (.Num p k) →
      NameFp ev p hp →
      (do
        let i1 ← declaration.identical.absorb declaration.identical.SEED 32#u64
        let i3 ← declaration.identical.absorb_wide i1 hp
        declaration.identical.absorb_nat i3 k) = Result.ok h →
      NameFp ev n h

/-- Exact structural fingerprint of a universe level handle (`declaration/identical.rs:244-272`). -/
inductive LevelFp (t : term.Terms) (ev : env.Environment) : U32 → U128 → Prop where
  | zero {l h} :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.u.levels (UScalar.cast .Usize l) =
        Result.ok .Zero →
      declaration.identical.absorb declaration.identical.SEED 0#u64 = Result.ok h →
      LevelFp t ev l h
  | param {l p hp h} :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.u.levels (UScalar.cast .Usize l) =
        Result.ok (.Param p) →
      NameFp ev p hp →
      (do
        let i1 ← declaration.identical.absorb declaration.identical.SEED 1#u64
        declaration.identical.absorb_wide i1 hp) = Result.ok h →
      LevelFp t ev l h
  | succ {l a ha h} :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.u.levels (UScalar.cast .Usize l) =
        Result.ok (.Succ a) →
      LevelFp t ev a ha →
      (do
        let i1 ← declaration.identical.absorb declaration.identical.SEED 2#u64
        declaration.identical.absorb_wide i1 ha) = Result.ok h →
      LevelFp t ev l h
  | max {l a b ha hb h} :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.u.levels (UScalar.cast .Usize l) =
        Result.ok (.Max a b) →
      LevelFp t ev a ha → LevelFp t ev b hb →
      (do
        let i1 ← declaration.identical.absorb declaration.identical.SEED 3#u64
        let i3 ← declaration.identical.absorb_wide i1 ha
        declaration.identical.absorb_wide i3 hb) = Result.ok h →
      LevelFp t ev l h
  | imax {l a b ha hb h} :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.u.levels (UScalar.cast .Usize l) =
        Result.ok (.IMax a b) →
      LevelFp t ev a ha → LevelFp t ev b hb →
      (do
        let i1 ← declaration.identical.absorb declaration.identical.SEED 4#u64
        let i3 ← declaration.identical.absorb_wide i1 ha
        declaration.identical.absorb_wide i3 hb) = Result.ok h →
      LevelFp t ev l h

/-- Exact structural fold of a `Const`'s universe arguments (`declaration/identical.rs:277-281`). -/
inductive ConstArgsFp (t : term.Terms) (ev : env.Environment) : List U32 → U128 → U128 → Prop where
  | nil {h} : ConstArgsFp t ev List.nil h h
  | cons {u us h₀ hu h₁ h₂} :
      LevelFp t ev u hu →
      declaration.identical.absorb_wide h₀ hu = Result.ok h₁ →
      ConstArgsFp t ev us h₁ h₂ →
      ConstArgsFp t ev (u :: us) h₀ h₂

/-- Exact structural fingerprint of an expression handle (`declaration/identical.rs:283-331`). -/
inductive ExprFp (inp : parse.Input) : U32 → U128 → Prop where
  | bound {e idx h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Bound idx)) →
      (do
        let i3 ← declaration.identical.absorb declaration.identical.SEED 10#u64
        let i4 ← lift (UScalar.cast .U64 idx)
        declaration.identical.absorb i3 i4) = Result.ok h →
      ExprFp inp e h
  | free {e idx h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Free idx)) →
      (do
        let i3 ← declaration.identical.absorb declaration.identical.SEED 11#u64
        let i4 ← lift (UScalar.cast .U64 idx)
        declaration.identical.absorb i3 i4) = Result.ok h →
      ExprFp inp e h
  | sort {e l hl h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Sort l)) →
      LevelFp inp.t inp.env l hl →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 12#u64
        declaration.identical.absorb_wide i2 hl) = Result.ok h →
      ExprFp inp e h
  | const {e n us sl hc h₀ h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Const n us)) →
      expr_ast.universe_args.UniverseArgs.as_slice us = Result.ok sl →
      ConstantFp inp n hc →
      (do
        let i ← declaration.identical.absorb declaration.identical.SEED 13#u64
        let i1 ← declaration.identical.absorb_wide i hc
        let i3 ← lift (UScalar.cast .U64 (Slice.len sl))
        declaration.identical.absorb i1 i3) = Result.ok h₀ →
      ConstArgsFp inp.t inp.env sl.val h₀ h →
      ExprFp inp e h
  | app {e a b ha hb h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.App a b)) →
      ExprFp inp a ha → ExprFp inp b hb →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 14#u64
        let i4 ← declaration.identical.absorb_wide i2 ha
        declaration.identical.absorb_wide i4 hb) = Result.ok h →
      ExprFp inp e h
  | lam {e a b ha hb h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Lam a b)) →
      ExprFp inp a ha → ExprFp inp b hb →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 15#u64
        let i4 ← declaration.identical.absorb_wide i2 ha
        declaration.identical.absorb_wide i4 hb) = Result.ok h →
      ExprFp inp e h
  | pi {e a b ha hb h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Pi a b)) →
      ExprFp inp a ha → ExprFp inp b hb →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 16#u64
        let i4 ← declaration.identical.absorb_wide i2 ha
        declaration.identical.absorb_wide i4 hb) = Result.ok h →
      ExprFp inp e h
  | letE {e a b c ha hb hc h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Let a b c)) →
      ExprFp inp a ha → ExprFp inp b hb → ExprFp inp c hc →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 17#u64
        let i4 ← declaration.identical.absorb_wide i2 ha
        let i6 ← declaration.identical.absorb_wide i4 hb
        declaration.identical.absorb_wide i6 hc) = Result.ok h →
      ExprFp inp e h
  | proj {e n idx a hn ha h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Proj n idx a)) →
      ConstantFp inp n hn → ExprFp inp a ha →
      (do
        let i3 ← declaration.identical.absorb declaration.identical.SEED 18#u64
        let i4 ← declaration.identical.absorb_wide i3 hn
        let i5 ← lift (UScalar.cast .U64 idx)
        let i6 ← declaration.identical.absorb i4 i5
        declaration.identical.absorb_wide i6 ha) = Result.ok h →
      ExprFp inp e h
  | nat {e n h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Nat n)) →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 19#u64
        let bu ← lift (alloc.sync.Arc.deref n)
        declaration.identical.absorb_nat i2 bu) = Result.ok h →
      ExprFp inp e h
  | str {e s h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Str s)) →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 20#u64
        let s4 ← lift (alloc.sync.Arc.deref s)
        let s5 ← alloc.string.String.as_str s4
        let s6 ← core.str.Str.as_bytes s5
        declaration.identical.absorb_bytes i2 s6) = Result.ok h →
      ExprFp inp e h

/-- Determinism of `ConstantFp`. -/
theorem ConstantFp.det {inp : parse.Input} {n : U32} {h₁ h₂ : U128}
    (h1 : ConstantFp inp n h₁) (h2 : ConstantFp inp n h₂) : h₁ = h₂ := by
  obtain ⟨di1, hd1, hf1⟩ := h1
  obtain ⟨di2, hd2, hf2⟩ := h2
  have hdi : di1 = di2 := Option.some.inj (Result.ok_injective (hd1.symm.trans hd2))
  subst hdi
  cases hm : di1.module with
  | Native m =>
    simp only [hm] at hf1 hf2
    exact Result.ok_injective (hf1.symm.trans hf2)
  | Local s =>
    simp only [hm] at hf1 hf2
    exact Result.ok_injective (hf1.symm.trans hf2)

/-- Determinism of `NameFp`. -/
theorem NameFp.det {ev : env.Environment} {n : U32} {h₁ h₂ : U128}
    (h1 : NameFp ev n h₁) (h2 : NameFp ev n h₂) : h₁ = h₂ := by
  induction h1 generalizing h₂ with
  | root hk hf =>
    cases h2 with
    | root _ hf2 => exact Result.ok_injective (hf.symm.trans hf2)
    | str hk2 _ _ => cases Result.ok_injective (hk.symm.trans hk2)
    | num hk2 _ _ => cases Result.ok_injective (hk.symm.trans hk2)
  | str hk _ hf ih =>
    cases h2 with
    | root hk2 _ => cases Result.ok_injective (hk.symm.trans hk2)
    | str hk2 hp2 hf2 =>
      cases Result.ok_injective (hk.symm.trans hk2)
      rw [ih hp2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | num hk2 _ _ => cases Result.ok_injective (hk.symm.trans hk2)
  | num hk _ hf ih =>
    cases h2 with
    | root hk2 _ => cases Result.ok_injective (hk.symm.trans hk2)
    | str hk2 _ _ => cases Result.ok_injective (hk.symm.trans hk2)
    | num hk2 hp2 hf2 =>
      cases Result.ok_injective (hk.symm.trans hk2)
      rw [ih hp2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)

/-- Determinism of `LevelFp`. -/
theorem LevelFp.det {t : term.Terms} {ev : env.Environment} {l : U32} {h₁ h₂ : U128}
    (h1 : LevelFp t ev l h₁) (h2 : LevelFp t ev l h₂) : h₁ = h₂ := by
  induction h1 generalizing h₂ with
  | zero hl hf =>
    cases h2 with
    | zero _ hf2 => exact Result.ok_injective (hf.symm.trans hf2)
    | param hl2 _ _ | succ hl2 _ _ | max hl2 _ _ _ | imax hl2 _ _ _ =>
      cases Result.ok_injective (hl.symm.trans hl2)
  | param hl hp hf =>
    cases h2 with
    | param hl2 hp2 hf2 =>
      cases Result.ok_injective (hl.symm.trans hl2)
      rw [NameFp.det hp hp2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | zero hl2 _ | succ hl2 _ _ | max hl2 _ _ _ | imax hl2 _ _ _ =>
      cases Result.ok_injective (hl.symm.trans hl2)
  | succ hl _ hf ih =>
    cases h2 with
    | succ hl2 ha2 hf2 =>
      cases Result.ok_injective (hl.symm.trans hl2)
      rw [ih ha2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | zero hl2 _ | param hl2 _ _ | max hl2 _ _ _ | imax hl2 _ _ _ =>
      cases Result.ok_injective (hl.symm.trans hl2)
  | max hl _ _ hf iha ihb =>
    cases h2 with
    | max hl2 ha2 hb2 hf2 =>
      cases Result.ok_injective (hl.symm.trans hl2)
      rw [iha ha2, ihb hb2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | zero hl2 _ | param hl2 _ _ | succ hl2 _ _ | imax hl2 _ _ _ =>
      cases Result.ok_injective (hl.symm.trans hl2)
  | imax hl _ _ hf iha ihb =>
    cases h2 with
    | imax hl2 ha2 hb2 hf2 =>
      cases Result.ok_injective (hl.symm.trans hl2)
      rw [iha ha2, ihb hb2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | zero hl2 _ | param hl2 _ _ | succ hl2 _ _ | max hl2 _ _ _ =>
      cases Result.ok_injective (hl.symm.trans hl2)

/-- Determinism of `ConstArgsFp`. -/
theorem ConstArgsFp.det {t : term.Terms} {ev : env.Environment} {us : List U32} {h₀ h₁ h₂ : U128}
    (h1 : ConstArgsFp t ev us h₀ h₁) (h2 : ConstArgsFp t ev us h₀ h₂) : h₁ = h₂ := by
  induction h1 generalizing h₂ with
  | nil => cases h2; rfl
  | cons hl hab _ ih =>
    cases h2 with
    | cons hl2 hab2 hrest2 =>
      rw [LevelFp.det hl hl2] at hab
      cases Result.ok_injective (hab.symm.trans hab2)
      exact ih hrest2

/-- Determinism of `ExprFp`. -/
theorem ExprFp.det {inp : parse.Input} {e : U32} {h₁ h₂ : U128}
    (h1 : ExprFp inp e h₁) (h2 : ExprFp inp e h₂) : h₁ = h₂ := by
  induction h1 generalizing h₂ with
  | bound hn hf =>
    cases h2 with
    | bound hn2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      exact Result.ok_injective (hf.symm.trans hf2)
    | free hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | app hn2 _ _ _ | lam hn2 _ _ _
    | pi hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | free hn hf =>
    cases h2 with
    | free hn2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | app hn2 _ _ _ | lam hn2 _ _ _
    | pi hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | sort hn hl hf =>
    cases h2 with
    | sort hn2 hl2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      rw [LevelFp.det hl hl2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | free hn2 _ | const hn2 _ _ _ _ | app hn2 _ _ _ | lam hn2 _ _ _
    | pi hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | const hn hsl hc hf hargs =>
    cases h2 with
    | const hn2 hsl2 hc2 hf2 hargs2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      cases Result.ok_injective (hsl.symm.trans hsl2)
      rw [ConstantFp.det hc hc2] at hf
      cases Result.ok_injective (hf.symm.trans hf2)
      exact ConstArgsFp.det hargs hargs2
    | bound hn2 _ | free hn2 _ | sort hn2 _ _ | app hn2 _ _ _ | lam hn2 _ _ _
    | pi hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | app hn _ _ hf iha ihb =>
    cases h2 with
    | app hn2 ha2 hb2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      rw [iha ha2, ihb hb2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | free hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | lam hn2 _ _ _
    | pi hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | lam hn _ _ hf iha ihb =>
    cases h2 with
    | lam hn2 ha2 hb2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      rw [iha ha2, ihb hb2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | free hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | app hn2 _ _ _
    | pi hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | pi hn _ _ hf iha ihb =>
    cases h2 with
    | pi hn2 ha2 hb2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      rw [iha ha2, ihb hb2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | free hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | app hn2 _ _ _
    | lam hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | letE hn _ _ _ hf iha ihb ihc =>
    cases h2 with
    | letE hn2 ha2 hb2 hc2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      rw [iha ha2, ihb hb2, ihc hc2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | free hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | app hn2 _ _ _
    | lam hn2 _ _ _ | pi hn2 _ _ _ | proj hn2 _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | proj hn hcn _ hf iha =>
    cases h2 with
    | proj hn2 hcn2 ha2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      rw [ConstantFp.det hcn hcn2, iha ha2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | free hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | app hn2 _ _ _
    | lam hn2 _ _ _ | pi hn2 _ _ _ | letE hn2 _ _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | nat hn hf =>
    cases h2 with
    | nat hn2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | free hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | app hn2 _ _ _
    | lam hn2 _ _ _ | pi hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | str hn hf =>
    cases h2 with
    | str hn2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | free hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | app hn2 _ _ _
    | lam hn2 _ _ _ | pi hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | nat hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))

/-- Structural fingerprint agreement (works for both unpacked and mapped inputs): `inp₂` agrees
with `inp₁` on every occupied node/level/name-key read and every defined `declaration_identity`. -/
def FingerprintsAgree (inp₁ inp₂ : parse.Input) : Prop :=
  (∀ (e : U32) nd, verified_arena.Arena.try_get inp₁.t.scope.nodes (UScalar.cast .Usize e) = Result.ok (some nd) →
    verified_arena.Arena.try_get inp₂.t.scope.nodes (UScalar.cast .Usize e) = Result.ok (some nd)) ∧
  (∀ (l : U32) u, verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp₁.t.u.levels (UScalar.cast .Usize l) = Result.ok u →
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp₂.t.u.levels (UScalar.cast .Usize l) = Result.ok u) ∧
  (∀ n k, env.Environment.name_key inp₁.env n = Result.ok k →
    env.Environment.name_key inp₂.env n = Result.ok k) ∧
  (∀ n d, parse.views.Input.declaration_identity inp₁ n = Result.ok (some d) →
    parse.views.Input.declaration_identity inp₂ n = Result.ok (some d))

theorem FingerprintsAgree.refl (inp : parse.Input) : FingerprintsAgree inp inp :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem FingerprintsAgree.trans {a b c : parse.Input}
    (h1 : FingerprintsAgree a b) (h2 : FingerprintsAgree b c) : FingerprintsAgree a c :=
  ⟨fun e nd h => h2.1 e nd (h1.1 e nd h),
   fun l u h => h2.2.1 l u (h1.2.1 l u h),
   fun n k h => h2.2.2.1 n k (h1.2.2.1 n k h),
   fun n d h => h2.2.2.2 n d (h1.2.2.2 n d h)⟩

theorem FingerprintsAgree.of_arenaExtends {inp₁ inp₂ : parse.Input}
    (hN : ArenaExtends inp₁.t.scope.nodes inp₂.t.scope.nodes)
    (hL : ArenaExtends inp₁.t.u.levels inp₂.t.u.levels)
    (hK : ArenaExtends inp₁.env.name_keys inp₂.env.name_keys)
    (hwN1 : InMemoryArenaWF inp₁.t.scope.nodes) (hwN2 : InMemoryArenaWF inp₂.t.scope.nodes)
    (_hwL1 : InMemoryArenaWF inp₁.t.u.levels) (_hwL2 : InMemoryArenaWF inp₂.t.u.levels)
    (_hwK1 : InMemoryArenaWF inp₁.env.name_keys) (_hwK2 : InMemoryArenaWF inp₂.env.name_keys)
    (hId : ∀ n d, parse.views.Input.declaration_identity inp₁ n = Result.ok (some d) →
      parse.views.Input.declaration_identity inp₂ n = Result.ok (some d)) :
    FingerprintsAgree inp₁ inp₂ := by
  refine ⟨fun e nd h => ?_, fun l u h => ?_, fun n k h => ?_, hId⟩
  · rw [arena_try_get_eq_append _ hwN1, ← arenaCell_eq_append hwN1] at h
    rw [arena_try_get_eq_append _ hwN2, ← arenaCell_eq_append hwN2]
    exact congrArg Result.ok (hN _ nd (Result.ok_injective h))
  · exact IndexExtends.of_extends hL (UScalar.cast .Usize l) u h
  · unfold env.Environment.name_key at h ⊢
    simp only [lift, bind_ok] at h ⊢
    exact IndexExtends.of_extends hK (UScalar.cast .Usize n) k h

theorem ConstantFp.mono {inp₁ inp₂ : parse.Input} {n : U32} {h : U128}
    (ha : FingerprintsAgree inp₁ inp₂) (hc : ConstantFp inp₁ n h) : ConstantFp inp₂ n h := by
  obtain ⟨di, hdi, hf⟩ := hc
  exact ⟨di, ha.2.2.2 n di hdi, hf⟩

theorem NameFp.mono {ev₁ ev₂ : env.Environment} {n : U32} {h : U128}
    (hK : ∀ m k, env.Environment.name_key ev₁ m = Result.ok k → env.Environment.name_key ev₂ m = Result.ok k)
    (hn : NameFp ev₁ n h) : NameFp ev₂ n h := by
  induction hn with
  | root hk hf => exact .root (hK _ _ hk) hf
  | str hk _ hf ih => exact .str (hK _ _ hk) ih hf
  | num hk _ hf ih => exact .num (hK _ _ hk) ih hf

theorem LevelFp.mono {t₁ t₂ : term.Terms} {ev₁ ev₂ : env.Environment} {l : U32} {h : U128}
    (hL : ∀ (m : U32) u, verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t₁.u.levels (UScalar.cast .Usize m) = Result.ok u →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t₂.u.levels (UScalar.cast .Usize m) = Result.ok u)
    (hK : ∀ m k, env.Environment.name_key ev₁ m = Result.ok k → env.Environment.name_key ev₂ m = Result.ok k)
    (hl : LevelFp t₁ ev₁ l h) : LevelFp t₂ ev₂ l h := by
  induction hl with
  | zero hi hf => exact .zero (hL _ _ hi) hf
  | param hi hp hf => exact .param (hL _ _ hi) (hp.mono hK) hf
  | succ hi _ hf ih => exact .succ (hL _ _ hi) ih hf
  | max hi _ _ hf iha ihb => exact .max (hL _ _ hi) iha ihb hf
  | imax hi _ _ hf iha ihb => exact .imax (hL _ _ hi) iha ihb hf

theorem ConstArgsFp.mono {t₁ t₂ : term.Terms} {ev₁ ev₂ : env.Environment} {us : List U32} {h₀ h : U128}
    (hL : ∀ (m : U32) u, verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t₁.u.levels (UScalar.cast .Usize m) = Result.ok u →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t₂.u.levels (UScalar.cast .Usize m) = Result.ok u)
    (hK : ∀ m k, env.Environment.name_key ev₁ m = Result.ok k → env.Environment.name_key ev₂ m = Result.ok k)
    (ha : ConstArgsFp t₁ ev₁ us h₀ h) : ConstArgsFp t₂ ev₂ us h₀ h := by
  induction ha with
  | nil => exact .nil
  | cons hl hab _ ih => exact .cons (hl.mono hL hK) hab ih

theorem ExprFp.mono {inp₁ inp₂ : parse.Input} {e : U32} {h : U128}
    (ha : FingerprintsAgree inp₁ inp₂) (he : ExprFp inp₁ e h) : ExprFp inp₂ e h := by
  induction he with
  | bound hn hf => exact .bound (ha.1 _ _ hn) hf
  | free hn hf => exact .free (ha.1 _ _ hn) hf
  | sort hn hl hf => exact .sort (ha.1 _ _ hn) (hl.mono ha.2.1 ha.2.2.1) hf
  | const hn hsl hc hf hargs =>
    exact .const (ha.1 _ _ hn) hsl (hc.mono ha) hf (hargs.mono ha.2.1 ha.2.2.1)
  | app hn _ _ hf iha ihb => exact .app (ha.1 _ _ hn) iha ihb hf
  | lam hn _ _ hf iha ihb => exact .lam (ha.1 _ _ hn) iha ihb hf
  | pi hn _ _ hf iha ihb => exact .pi (ha.1 _ _ hn) iha ihb hf
  | letE hn _ _ _ hf iha ihb ihc => exact .letE (ha.1 _ _ hn) iha ihb ihc hf
  | proj hn hcn _ hf iha => exact .proj (ha.1 _ _ hn) (hcn.mono ha) iha hf
  | nat hn hf => exact .nat (ha.1 _ _ hn) hf
  | str hn hf => exact .str (ha.1 _ _ hn) hf

/-- **Real Structural Cache Validity (`FingerprintsValidFor`):**
every cached entry in `f.{constants, names, levels, exprs}` equals the genuine structural
128-bit fingerprint (`ConstantFp` / `NameFp` / `LevelFp` / `ExprFp`) of its handle in `inp`. -/
def FingerprintsValidFor (inp : parse.Input) (f : declaration.identical.Fingerprints) : Prop :=
  (∀ n h, fxGetU32 f.constants n = some h → ConstantFp inp n h) ∧
  (∀ n h, fxGetU32 f.names n = some h → NameFp inp.env n h) ∧
  (∀ l h, fxGetU32 f.levels l = some h → LevelFp inp.t inp.env l h) ∧
  (∀ e h, fxGetU32 f.exprs e = some h → ExprFp inp e h)

theorem FingerprintsValidFor.empty {inp : parse.Input} {f : declaration.identical.Fingerprints}
    (hdef : declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default = Result.ok f) :
    FingerprintsValidFor inp f := by
  unfold declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default at hdef
  obtain ⟨hm, hhm, hdef⟩ := bind_eq_ok hdef
  cases Result.ok_injective hdef
  have hEmpty : ∀ k h, fxGetU32 hm k = some h → False := by
    intro k h hk
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, -, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    simp [fxGetU32, KernelModel.FiniteMap.empty] at hk
  exact ⟨fun n h hk => (hEmpty n h hk).elim,
    fun n h hk => (hEmpty n h hk).elim,
    fun l h hk => (hEmpty l h hk).elim,
    fun e h hk => (hEmpty e h hk).elim⟩

theorem FingerprintsValidFor.mono {inp₁ inp₂ : parse.Input} {f : declaration.identical.Fingerprints}
    (hf : FingerprintsValidFor inp₁ f) (hagree : FingerprintsAgree inp₁ inp₂) :
    FingerprintsValidFor inp₂ f :=
  ⟨fun n h hk => (hf.1 n h hk).mono hagree,
   fun n h hk => (hf.2.1 n h hk).mono hagree.2.2.1,
   fun l h hk => (hf.2.2.1 l h hk).mono hagree.2.1 hagree.2.2.1,
   fun e h hk => (hf.2.2.2 e h hk).mono hagree⟩

/-- Elimination lemma: any cached expression fingerprint in a valid `Fingerprints` cache
satisfies `ExprFp inp e h`. -/
theorem FingerprintsValidFor.elim_expr {inp : parse.Input} {f : declaration.identical.Fingerprints}
    (hf : FingerprintsValidFor inp f) {e : U32} {h : U128}
    (hk : fxGetU32 f.exprs e = some h) : ExprFp inp e h :=
  hf.2.2.2 e h hk

/-- Per-row environment well-formedness (plain `Prop` conjunction, no `structure`),
capturing the exact row-local obligations of `EnvOK` so masked partial definitions
can be restored into `env.decls` while preserving `EnvOK`. -/
def DeclRowOK (t : term.Terms) (ev : env.Environment) (d : env.Decl) : Prop :=
  TermClosed t d.ty ∧
  (∀ val hints, d.kind = .Definition val hints → TermClosed t val) ∧
  (∀ np ni nm nmin rules k ind r,
    d.kind = .Recursor np ni nm nmin rules k ind → r ∈ rules.val → TermClosed t r.rhs) ∧
  (∀ np ni ctors rec refl nst all res idx,
    d.kind = .Inductive np ni ctors rec refl nst all res idx → res.val < arenaLen t.u.levels) ∧
  (∀ parent cparams fields,
    d.kind = .Constructor parent cparams fields → fields.val ≤ 2 ^ 32) ∧
  (∀ text, arenaCell ev.names d.name.val = some text → text ∈ reservedTexts →
    d.unsafe_ = false ∧ d.«partial» = false) ∧
  d.name.val < arenaLen ev.names ∧
  (∀ q, d.kind = .Quot q → ∃ x, StdModel.strOfString q = Result.ok x)

theorem DeclRowOK.ofEnvOK {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hE : EnvOK t ev ctx rows) {n : U32} {d : env.Decl}
    (hr : rows n = some d) : DeclRowOK t ev d := by
  have hdn : d.name = n := hE.table.names n d hr
  refine ⟨hE.tyClosed n d hr, fun v h hk => hE.valueClosed n d v h hr hk,
    fun np ni nm nmin rules k ind r hk hmem => hE.rhsClosed n d np ni nm nmin rules k ind r hr hk hmem,
    fun np ni ctors rec refl nst all res idx hk => hE.resLevel n d np ni ctors rec refl nst all res idx hr hk,
    fun parent cparams fields hk => hE.ctorFields n d parent cparams fields hr hk,
    fun text hc ht => hE.reservedSafe n d text hr (by rw [← hdn]; exact hc) ht,
    by rw [hdn]; exact hE.rowsNamed n d hr,
    fun q hk => hE.quotKind n d q hr hk⟩

theorem DeclRowOK.mono {t t' : term.Terms} {ev ev' : env.Environment} {d : env.Decl}
    (h : DeclRowOK t ev d)
    (hxN : ArenaExtends t.scope.nodes t'.scope.nodes)
    (hLenL : arenaLen t.u.levels ≤ arenaLen t'.u.levels)
    (hxNm : ArenaExtends ev.names ev'.names)
    (hwf : InMemoryArenaWF ev.names) (hwf' : InMemoryArenaWF ev'.names) :
    DeclRowOK t' ev' d := by
  obtain ⟨hty, hval, hrhs, hres, hctor, hresSafe, hlt, hquot⟩ := h
  have hTc : ∀ {e}, TermClosed t e → TermClosed t' e := fun h => termClosed_mono h hxN
  have hlt' : d.name.val < arenaLen ev'.names := by
    obtain ⟨s, hs⟩ := arenaCell_of_lt hwf hlt
    exact arenaCell_some_lt hwf' (hxNm d.name.val s hs)
  refine ⟨hTc hty, fun v hi hk => hTc (hval v hi hk),
    fun np ni nm nmin rules k ind r hk hm => hTc (hrhs np ni nm nmin rules k ind r hk hm),
    fun np ni ctors rec refl nst all res idx hk => Nat.lt_of_lt_of_le (hres np ni ctors rec refl nst all res idx hk) hLenL,
    hctor, fun text hc ht => ?_, hlt', hquot⟩
  obtain ⟨s, hs⟩ := arenaCell_of_lt hwf hlt
  have hs' := hxNm d.name.val s hs
  rw [hc] at hs'
  cases Option.some.inj hs'
  exact hresSafe text hs ht

/-! #### Strengthened Partial-Axiom Mask Coherence, Active-View Routing, and Scoped Resolution -/

/-- **Partial-Axiom Mask Coherence (`PartialMaskCoherent`):**
records exact axiom kind, original signature (`params`, `ty`), cleared `partial` flag and
`identity = none`, requested imported owner (`owner ≠ cur`, `includes cur owner`, resolved from
`(modIdx, display)` in `views.modules` / `views.copies`), and pairwise-distinct saved names so
exact restoration requires no external disjointness hypothesis. -/
def PartialMaskCoherent (inp : parse.Input) (rows : U32 → Option env.Decl) : Prop :=
  (inp.views.current = none → inp.views.partial_definitions.val = []) ∧
  inp.views.partial_definitions.val.Pairwise (fun a b => a.name ≠ b.name) ∧
  ∀ orig ∈ inp.views.partial_definitions.val,
    orig.«partial» = true ∧
    DeclRowOK inp.t inp.env orig ∧
    (∃ cur owner,
      inp.views.current = some cur ∧
      mapGetU32 inp.views.owner orig.name = Result.ok (some owner) ∧
      owner ≠ cur ∧
      parse.views.ModuleViews.includes inp.views cur owner = Result.ok true ∧
      ∃ modIdx display,
        mapGetU32 inp.views.modules modIdx = Result.ok (some owner) ∧
        (orig.name = display ∨
          ∃ copies, mapGetU32Vec inp.views.copies display = Result.ok (some copies) ∧
            orig.name ∈ copies.val)) ∧
    ∃ masked,
      rows orig.name = some masked ∧
      masked.name = orig.name ∧
      masked.params = orig.params ∧
      masked.ty = orig.ty ∧
      masked.kind = env.Kind.Axiom ∧
      masked.unsafe_ = true ∧
      masked.«partial» = false ∧
      masked.identity = none

/-- Visibility of declaration key `n` in `inp`'s active module view (`views.rs:222-226`).
Always holds when `inp.views.current = none`. -/
def ViewVisible (inp : parse.Input) (n : U32) : Prop :=
  parse.views.ModuleViews.visible inp.views n = Result.ok true

/-- Totality of the view/name lookup tables needed to resolve `parse.views.Input.spelling` on any
spelling without runtime out-of-bounds or corrupt-flat-map failure. -/
def ViewsMapsTotal (inp : parse.Input) : Prop :=
  inp.views.«local».flat = none ∧
  (∀ text, ∃ o, nameGet inp.env text = Result.ok o) ∧
  (∀ n, ∃ o, mapGetU32 inp.views.owner n = Result.ok o) ∧
  (∀ cur, inp.views.current = some cur →
    ∃ cl, storage.Base.Insts.CoreOpsIndexIndexUsizeT.index inp.views.closures (UScalar.cast .Usize cur) = Result.ok cl) ∧
  BaseLenWF inp.views.closures

/-- **Active-View Routing Coherence (`ViewRoutingCoherent`):**
matches `parse/views.rs:426-457,749-759` in both modes:
- Outside a view (`current = none`): `views.local` and `views.minted` are both empty (`len = 0` and
  every lookup returns `none`).
- Inside an active view (`current = some cur`):
  - Every routed entry `(d, c)` in `views.local` is either a distinct visible copy `c ≠ d`
    registered in `views.copies[d]` (selected by `select_all` or installed by `register`), or a
    copy recorded in `views.minted[c] = some d`.
  - Every minted entry `(c, d)` in `views.minted` is routed from `d` in `views.local` and is
    either not yet installed (`rows c = none`) or installed as a copy `c ≠ d` owned by `cur`
    (`owner[c] = some cur`, `copy_of[c] = some d`, `c ∈ copies[d]`), cleared on `clear_view`.
- Plus `ViewsMapsTotal inp` ensuring `views.local` is in-memory and spelling/visibility lookups
  are total. -/
def ViewRoutingCoherent (inp : parse.Input) (rows : U32 → Option env.Decl) : Prop :=
  (inp.views.current = none →
    mapLenU32 inp.views.«local» = Result.ok 0#usize ∧
    (∀ d, mapGetU32 inp.views.«local» d = Result.ok none) ∧
    mapLenU32 inp.views.minted = Result.ok 0#usize ∧
    ∀ c, mapGetU32 inp.views.minted c = Result.ok none) ∧
  (∀ cur, inp.views.current = some cur →
    (∀ d c, mapGetU32 inp.views.«local» d = Result.ok (some c) →
      (c ≠ d ∧ ViewVisible inp c ∧
        ∃ copies, mapGetU32Vec inp.views.copies d = Result.ok (some copies) ∧ c ∈ copies.val) ∨
      mapGetU32 inp.views.minted c = Result.ok (some d)) ∧
    (∀ c d, mapGetU32 inp.views.minted c = Result.ok (some d) →
      mapGetU32 inp.views.«local» d = Result.ok (some c) ∧
      (rows c = none ∨
        (c ≠ d ∧
         mapGetU32 inp.views.owner c = Result.ok (some cur) ∧
         mapGetU32 inp.views.copy_of c = Result.ok (some d) ∧
         ∃ copies, mapGetU32Vec inp.views.copies d = Result.ok (some copies) ∧ c ∈ copies.val)))) ∧
  ViewsMapsTotal inp

/-- Any installed declaration `d` routed in `views.local` to `c` satisfies `c ≠ d`
(both before and after installing a minted copy). -/
theorem ViewRoutingCoherent.installed_routed_ne {inp : parse.Input} {rows : U32 → Option env.Decl}
    (hVrc : ViewRoutingCoherent inp rows) {cur : U32} (hcur : inp.views.current = some cur)
    {d c : U32} {row : env.Decl} (hr : rows d = some row)
    (hloc : mapGetU32 inp.views.«local» d = Result.ok (some c)) : c ≠ d := by
  rcases (hVrc.2.1 cur hcur).1 d c hloc with ⟨hne, _, _⟩ | hm
  · exact hne
  · rcases ((hVrc.2.1 cur hcur).2 c d hm).2 with hnone | ⟨hne, _⟩
    · intro heq; subst heq; rw [hr] at hnone; cases hnone
    · exact hne

/-- Physical binding table at an active view scope (`ideas/m4-entry-points-and-footprint.md` §2.1):
resolves EVERY visible installed row (including visible `unsafe_` / `partial` rows, whose
`coordPhys` is `none`) and supports exact uncopied visible fixed spellings. -/
structure PhysicalBindingTable (ζ : Sigs) where
  resolvePhys : U32 → Option Occurrence
  coordPhys   : Occurrence → Option (RoleCoord (ζ := ζ))
  supportPhys : Lean.Name → Option Occurrence

/-- **`BindingTableAtView` (`kernel-end-statement.md` §2.1 & `m4-blueprint.md` §2.1):**
relates the physical table `B_phys` and its safe projection `B_safe` at `inp`'s active view:
1. `B_phys.resolvePhys` resolves every visible installed row and returns `none` for invisible/absent rows.
2. Unsafe and partial rows carry `B_phys.coordPhys occ = none`.
3. `B_safe` is the exact safe projection of `B_phys` (keeping only occurrences with a `RoleCoord`).
4. `B_phys.supportPhys` binds a fixed spelling `sp ∈ fixedSpellings` at key `n` iff `n` is installed,
   visible in `inp.views`, and NOT routed to a copy (`visible_constant inp n = ok n`). -/
def BindingTableAtView {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    (inp : parse.Input) (rows : U32 → Option env.Decl)
    (B_phys : PhysicalBindingTable ζ) (B_safe : BindingTable E pre) : Prop :=
  (∀ n, (B_phys.resolvePhys n).isSome ↔ (rows n).isSome ∧ ViewVisible inp n) ∧
  (∀ n d occ, rows n = some d → B_phys.resolvePhys n = some occ →
    (d.unsafe_ = true ∨ d.«partial» = true) → B_phys.coordPhys occ = none) ∧
  (∀ n occ, B_safe.resolve n = some occ ↔
    B_phys.resolvePhys n = some occ ∧ ∃ rc, B_phys.coordPhys occ = some rc) ∧
  (∀ occ, B_safe.coord occ = B_phys.coordPhys occ) ∧
  (∀ sp occ, B_safe.support sp = some occ ↔
    B_phys.supportPhys sp = some occ ∧ ∃ rc, B_phys.coordPhys occ = some rc) ∧
  (∀ sp n, sp ∈ fixedSpellings → nameGet inp.env (toStr sp.toString) = Result.ok (some n) →
    ((∃ occ, B_phys.supportPhys sp = some occ ∧ B_phys.resolvePhys n = some occ) ↔
      (rows n).isSome ∧ ViewVisible inp n ∧ parse.views.Input.visible_constant inp n = Result.ok n))

/-- Exact characterization of `parse.views.Input.spelling` (`parse/views.rs:797-800`):
returns `some n` iff `nameGet inp.env text = ok (some n)`, `n` is installed in `rows`,
`ViewVisible inp n`, and `visible_constant inp n = ok n` (never routed to a copy). -/
theorem input_spelling_iff {inp : parse.Input} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hE : EnvOK inp.t inp.env ctx rows) (text : Str) (n : U32) :
    parse.views.Input.spelling inp text = Result.ok (some n) ↔
      nameGet inp.env text = Result.ok (some n) ∧
      (rows n).isSome ∧
      ViewVisible inp n ∧
      parse.views.Input.visible_constant inp n = Result.ok n := by
  have hck : ∀ m, storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      inp.env.decls m = Result.ok (rows m).isSome := fun m => by
    unfold storage.Map.contains_key
    have hm := hE.table.map m
    unfold lookupDeclInMap at hm
    rw [hm, bind_ok]
    cases rows m <;> rfl
  constructor
  · intro h
    unfold parse.views.Input.spelling at h
    simp only [env.Environment.impl.name_map, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | none => cases Result.ok_injective h
    | some val =>
      obtain ⟨vis, hvis, h⟩ := bind_eq_ok h
      by_cases hveq : vis = val
      · subst hveq
        simp only [↓reduceIte, env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok] at h
        rw [hck vis, bind_ok] at h
        cases hsm : (rows vis).isSome with
        | false =>
          rw [hsm] at h
          simp only [Bool.false_eq_true, ↓reduceIte, core.bool.Bool.then_some] at h
          cases Result.ok_injective h
        | true =>
          rw [hsm] at h
          simp only [↓reduceIte] at h
          obtain ⟨bv, hbv, h⟩ := bind_eq_ok h
          unfold core.bool.Bool.then_some at h
          cases bv with
          | false => simp at h
          | true =>
            simp only [↓reduceIte] at h
            cases Option.some.inj (Result.ok_injective h)
            exact ⟨ho, hsm, hbv, hvis⟩
      · simp only [hveq, ↓reduceIte, core.bool.Bool.then_some] at h
        cases Result.ok_injective h
  · rintro ⟨hng, hsm, hvis, hvc⟩
    unfold parse.views.Input.spelling
    simp only [env.Environment.impl.name_map, alloc.sync.Arc.deref, bind_ok]
    simp only [nameGet, alloc.sync.Arc.deref] at hng
    rw [hng, bind_ok]
    dsimp only
    rw [hvc, bind_ok]
    simp only [↓reduceIte, env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok]
    rw [hck n, hsm, bind_ok]
    simp only [↓reduceIte]
    unfold ViewVisible at hvis
    rw [hvis, bind_ok]
    rfl

/-- Protected-spelling non-shadowing in an active view: no visible safe fixed spelling is routed
to a different copy name. -/
def ProtectedSpellingsUnshadowed (inp : parse.Input) (rows : U32 → Option env.Decl) : Prop :=
  ∀ sp ∈ fixedSpellings, ∀ n d,
    nameGet inp.env (toStr sp.toString) = Result.ok (some n) →
    rows n = some d → d.unsafe_ = false → d.«partial» = false →
    ViewVisible inp n →
    parse.views.Input.visible_constant inp n = Result.ok n

/-- `visible_constant` returns `n` unchanged whenever `views.local[n] = none`. -/
theorem visible_constant_eq_of_local_none {inp : parse.Input} {n : U32}
    (hloc : mapGetU32 inp.views.«local» n = Result.ok none) :
    parse.views.Input.visible_constant inp n = Result.ok n := by
  unfold parse.views.Input.visible_constant
  obtain ⟨len, hlen⟩ := mapLenU32_total inp.views.«local»
  unfold mapLenU32 at hlen; rw [hlen, bind_ok]
  split
  · rfl
  · unfold mapGetU32 at hloc; rw [hloc, bind_ok]
    simp [core.option.OptionShared0T.copied, core.option.Option.unwrap_or]

/-- `ProtectedSpellingsUnshadowed` holds automatically for any view where no fixed spelling is
routed in `views.local` (including all unshadowed views). -/
theorem protectedSpellingsUnshadowed_of_local_none {inp : parse.Input} {rows : U32 → Option env.Decl}
    (hUnshadow : ∀ sp ∈ fixedSpellings, ∀ n,
      nameGet inp.env (toStr sp.toString) = Result.ok (some n) →
      mapGetU32 inp.views.«local» n = Result.ok none) :
    ProtectedSpellingsUnshadowed inp rows :=
  fun sp hsp n _ hng _ _ _ _ => visible_constant_eq_of_local_none (hUnshadow sp hsp n hng)

/-- Outside an active view (`inp.views.current = none`), `ViewRoutingCoherent` immediately implies
`ProtectedSpellingsUnshadowed`. -/
theorem protectedSpellingsUnshadowed_of_none {inp : parse.Input} {rows : U32 → Option env.Decl}
    (hVrc : ViewRoutingCoherent inp rows) (hcur : inp.views.current = none) :
    ProtectedSpellingsUnshadowed inp rows :=
  protectedSpellingsUnshadowed_of_local_none fun _ _ n _ => (hVrc.1 hcur).2.1 n

/-- **LIVE vs. View-Scoped Spelling Agreement (`ideas/m4-entry-points-and-footprint.md` §2.1):**
under `ProtectedSpellingsUnshadowed`, `synthetic.Context.LIVE` and `parse.views.Input.spelling`
agree on every visible safe fixed spelling (while invisible or copy-shadowed spellings resolve to
`none` in `Input.spelling`). -/
theorem live_vs_scoped_spelling_agree {inp : parse.Input} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hE : EnvOK inp.t inp.env ctx rows)
    (hProt : ProtectedSpellingsUnshadowed inp rows)
    {sp : Lean.Name} (hsp : sp ∈ fixedSpellings) {n : U32} {d : env.Decl}
    (hr : rows n = some d) (hu : d.unsafe_ = false) (hp : d.«partial» = false)
    (hvis : ViewVisible inp n) :
    synthetic.resolve inp.env synthetic.Context.LIVE (toStr sp.toString) = Result.ok (some n) ↔
      parse.views.Input.spelling inp (toStr sp.toString) = Result.ok (some n) := by
  have hLive : synthetic.resolve inp.env synthetic.Context.LIVE (toStr sp.toString) = Result.ok (some n) ↔
      nameGet inp.env (toStr sp.toString) = Result.ok (some n) := by
    rw [resolve_live_get inp.env synthetic.Context.LIVE (toStr sp.toString)
      (by simp [synthetic.Context.LIVE])]
    constructor
    · intro h; obtain ⟨o, ho, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ho
    · intro h; rw [h, bind_ok]
  rw [hLive, input_spelling_iff hE]
  constructor
  · intro hng
    exact ⟨hng, by simp [hr], hvis, hProt sp hsp n d hng hr hu hp hvis⟩
  · exact fun h => h.1

/-- View-scoped physical `World`: masks out declarations owned by modules outside the active view's
import closure while keeping `known` intact (so `GenKnownMatch` is preserved per blueprint §2.1). -/
noncomputable def viewScopedWorld (inp : parse.Input) (W : World) : World := by
  classical exact
  { W with
    decl := fun n => if ViewVisible inp n then W.decl n else none
    authorized := fun n => ViewVisible inp n ∧ W.authorized n }

/-- View-scoped safe `BindingTable`: restricts `resolve` to `ViewVisible inp n` and `support` to
visible, uncopied fixed spellings (masking out rows owned by non-imported modules). -/
noncomputable def viewScopedBinding {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    (inp : parse.Input) (g : GenContextC) (B : BindingTable E pre) : BindingTable E pre := by
  classical exact
  { resolve := fun n => if ViewVisible inp n then B.resolve n else none
    coord := B.coord
    indDecor := B.indDecor
    coordInj := B.coordInj
    seedPriv := B.seedPriv
    support := fun sp =>
      match g.resolve sp, B.support sp with
      | some n, some occ =>
        if B.resolve n = some occ ∧ ViewVisible inp n ∧
            parse.views.Input.visible_constant inp n = Result.ok n
        then some occ else none
      | _, _ => none }

/-- Materialize the view-scoped `LogicalWorld` of `T` at `inp`'s active view. -/
noncomputable def M4Target.toScopedLogicalWorld (T : M4Target) (inp : parse.Input) (hE : EnvWF T.base.E) :
    LogicalWorld :=
  let L := T.toLogicalWorld inp hE
  LogicalWorld.mk L.ζ L.E L.hE L.pre (viewScopedBinding inp T.base.g L.B) L.nodes L.srcLevels
    L.ps L.hnodup L.unsafe_ L.partial_

/-- Outside an active view (`current = none`), `viewScopedWorld` is the exact global `World`. -/
theorem viewScopedWorld_none {inp : parse.Input} (hcur : inp.views.current = none) (W : World) :
    viewScopedWorld inp W = W := by
  have hv : ∀ n, ViewVisible inp n := fun n => by
    unfold ViewVisible parse.views.ModuleViews.visible; rw [hcur]
  cases W
  unfold viewScopedWorld
  simp only [hv, ↓reduceIte, true_and]

private theorem litC_viewScoped {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {inp : parse.Input} {g : GenContextC} {B : BindingTable E pre}
    {sp : Lean.Name} {ℓ : Nat} {us : List (Level ℓ)} {t : Expr ζ ℓ 0}
    (hSupp : ∀ occ, B.support sp = some occ → (viewScopedBinding inp g B).support sp = some occ)
    (h : litC E B sp us = some t) :
    litC E (viewScopedBinding inp g B) sp us = some t := by
  unfold litC at h ⊢
  cases hs : B.support sp with
  | none => simp [hs] at h
  | some occ =>
    rw [hs] at h
    rw [hSupp occ hs]
    exact h

private theorem litN_viewScoped {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {inp : parse.Input} {g : GenContextC} {B : BindingTable E pre}
    (hSupp : ∀ sp, sp ∈ [`Nat.zero, `Nat.succ] → ∀ occ,
      B.support sp = some occ → (viewScopedBinding inp g B).support sp = some occ)
    {ℓ : Nat} {k : Nat} {t : Expr ζ ℓ 0}
    (h : litN E B k = some t) :
    litN E (viewScopedBinding inp g B) k = some t := by
  induction k generalizing t with
  | zero => exact litC_viewScoped (hSupp `Nat.zero (by simp)) h
  | succ k ih =>
    unfold litN at h ⊢
    cases hs : litC E B `Nat.succ List.nil with
    | none => rw [hs] at h; cases h
    | some ts =>
      rw [hs] at h
      cases hk : litN E B k with
      | none => rw [hk] at h; cases h
      | some tk =>
        rw [hk] at h
        rw [litC_viewScoped (hSupp `Nat.succ (by simp)) hs, ih hk]
        exact h

private theorem litList_viewScoped {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {inp : parse.Input} {g : GenContextC} {B : BindingTable E pre}
    (hSupp : ∀ sp, sp ∈ [`Nat.zero, `Nat.succ, `Char, `Char.ofNat, `List.nil, `List.cons] →
      ∀ occ, B.support sp = some occ → (viewScopedBinding inp g B).support sp = some occ)
    {ℓ : Nat} {cs : List Char} {t : Expr ζ ℓ 0}
    (h : Leap.EndStatement.litL E B cs = some t) :
    Leap.EndStatement.litL E (viewScopedBinding inp g B) cs = some t := by
  induction cs generalizing t with
  | nil =>
    unfold Leap.EndStatement.litL at h ⊢
    cases h1 : litC E B `List.nil (List.cons Level.zero List.nil) with
    | none => rw [h1] at h; cases h
    | some t1 =>
      rw [h1] at h
      cases h2 : litC E B `Char List.nil with
      | none => rw [h2] at h; cases h
      | some t2 =>
        rw [h2] at h
        rw [litC_viewScoped (hSupp `List.nil (by simp)) h1,
          litC_viewScoped (hSupp `Char (by simp)) h2]
        exact h
  | cons c cs ih =>
    unfold Leap.EndStatement.litL at h ⊢
    cases h1 : litC E B `List.cons (List.cons Level.zero List.nil) with
    | none => rw [h1] at h; cases h
    | some t1 =>
      rw [h1] at h
      cases h2 : litC E B `Char List.nil with
      | none => rw [h2] at h; cases h
      | some t2 =>
        rw [h2] at h
        cases h3 : litC E B `Char.ofNat List.nil with
        | none => rw [h3] at h; cases h
        | some t3 =>
          rw [h3] at h
          cases h4 : litN E B c.toNat with
          | none => rw [h4] at h; cases h
          | some t4 =>
            rw [h4] at h
            cases h5 : Leap.EndStatement.litL E B cs with
            | none => rw [h5] at h; cases h
            | some t5 =>
              rw [h5] at h
              rw [litC_viewScoped (hSupp `List.cons (by simp)) h1,
                litC_viewScoped (hSupp `Char (by simp)) h2,
                litC_viewScoped (hSupp `Char.ofNat (by simp)) h3,
                litN_viewScoped (fun sp hsp => hSupp sp (by simp at hsp ⊢; tauto)) h4, ih h5]
              exact h

private theorem litS_viewScoped {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {inp : parse.Input} {g : GenContextC} {B : BindingTable E pre}
    (hSupp : ∀ sp, sp ∈ [`Nat.zero, `Nat.succ, `Char, `Char.ofNat, `List.nil, `List.cons, `String.ofList] →
      ∀ occ, B.support sp = some occ → (viewScopedBinding inp g B).support sp = some occ)
    {ℓ : Nat} {s : String} {t : Expr ζ ℓ 0}
    (h : Leap.EndStatement.litS E B s = some t) :
    Leap.EndStatement.litS E (viewScopedBinding inp g B) s = some t := by
  unfold Leap.EndStatement.litS at h ⊢
  cases h1 : litC E B `String.ofList List.nil with
  | none => rw [h1] at h; cases h
  | some t1 =>
    rw [h1] at h
    cases h2 : Leap.EndStatement.litL E B s.toList with
    | none => rw [h2] at h; cases h
    | some t2 =>
      rw [h2] at h
      rw [litC_viewScoped (hSupp `String.ofList (by simp)) h1,
        litList_viewScoped (fun sp hsp => hSupp sp (by simp at hsp ⊢; tauto)) h2]
      exact h

private theorem exprDenotes_viewScoped {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {inp : parse.Input} {g : GenContextC} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    (hSupp : ∀ sp, sp ∈ [`Nat.zero, `Nat.succ, `Char, `Char.ofNat, `List.nil, `List.cons, `String.ofList] →
      ∀ occ, B.support sp = some occ → (viewScopedBinding inp g B).support sp = some occ)
    {n m : Nat} {Ξ : Leap.EndStatement.LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {t : Expr ζ ps.length n}
    (h : ExprDenotes E K B nodes levels ps hnodup Ξ φ e t)
    (hVis : ∀ c, CTermNames (fun x => nodes x.val) e c → ViewVisible inp c) :
    ExprDenotes E K (viewScopedBinding inp g B) nodes levels ps hnodup Ξ φ e t := by
  induction h with
  | bound hlt hc => exact .bound hlt hc
  | free hc hφ => exact .free hc hφ
  | sort hc hu => exact .sort hc hu
  | const hc hres hco hus hden =>
    refine .const hc ?_ hco hus hden
    dsimp only [viewScopedBinding]
    simp only [hVis _ (.const hc), ↓reduceIte]
    exact hres
  | app hc _ _ ih1 ih2 =>
    exact .app hc (ih1 fun c hm => hVis c (.appL hc hm)) (ih2 fun c hm => hVis c (.appR hc hm))
  | lam hc _ _ ih1 ih2 =>
    exact .lam hc (ih1 fun c hm => hVis c (.lamDom hc hm)) (ih2 fun c hm => hVis c (.lamBody hc hm))
  | pi hc _ _ ih1 ih2 =>
    exact .pi hc (ih1 fun c hm => hVis c (.piDom hc hm)) (ih2 fun c hm => hVis c (.piBody hc hm))
  | letE hc _ _ _ ih1 ih2 ih3 =>
    exact .letE hc (ih1 fun c hm => hVis c (.letTy hc hm))
      (ih2 fun c hm => hVis c (.letVal hc hm)) (ih3 fun c hm => hVis c (.letBody hc hm))
  | natLit hc hlit =>
    exact .natLit hc (litN_viewScoped (fun sp hsp => hSupp sp (by simp at hsp ⊢; tauto)) hlit)
  | strLit hc hlit => exact .strLit hc (litS_viewScoped hSupp hlit)
  | proj hc hres hco hdec hcu hlt hf _ hty hst hgp ih =>
    refine .proj hc ?_ hco hdec hcu hlt hf (ih fun c hm => hVis c (.projRecv hc hm)) hty hst hgp
    dsimp only [viewScopedBinding]
    simp only [hVis _ (.projOwner hc), ↓reduceIte]
    exact hres

private theorem exprProjTeleOK_viewScoped {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {inp : parse.Input} {g : GenContextC} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node}
    {ℓ n : Nat} {e : U32} {t : Expr ζ ℓ n}
    (h : ExprProjTeleOK E B nodes e t)
    (hVis : ∀ c, CTermNames (fun x => nodes x.val) e c → ViewVisible inp c) :
    ExprProjTeleOK E (viewScopedBinding inp g B) nodes e t := by
  induction h with
  | bound hc => exact .bound hc
  | free hc => exact .free hc
  | sort hc => exact .sort hc
  | const hc => exact .const hc
  | natLit hc => exact .natLit hc
  | strLit hc => exact .strLit hc
  | app hc _ _ ih1 ih2 =>
    exact .app hc (ih1 fun c hm => hVis c (.appL hc hm)) (ih2 fun c hm => hVis c (.appR hc hm))
  | lam hc _ _ ih1 ih2 =>
    exact .lam hc (ih1 fun c hm => hVis c (.lamDom hc hm)) (ih2 fun c hm => hVis c (.lamBody hc hm))
  | pi hc _ _ ih1 ih2 =>
    exact .pi hc (ih1 fun c hm => hVis c (.piDom hc hm)) (ih2 fun c hm => hVis c (.piBody hc hm))
  | letE hc _ _ _ ih1 ih2 ih3 =>
    exact .letE hc (ih1 fun c hm => hVis c (.letTy hc hm))
      (ih2 fun c hm => hVis c (.letVal hc hm)) (ih3 fun c hm => hVis c (.letBody hc hm))
  | proj hc hres hco hdec hcu hlt hf _ hpt ih =>
    refine .proj hc ?_ hco hdec hcu hlt hf (ih fun c hm => hVis c (.projRecv hc hm)) hpt
    dsimp only [viewScopedBinding]
    simp only [hVis _ (.projOwner hc), ↓reduceIte]
    exact hres

private theorem cFootprint_viewScoped_back {inp : parse.Input} {W : World} {g : GenContextC}
    {K : U32 → Prop} {n : U32}
    (h : CFootprint (viewScopedWorld inp W) g (fun m => K m ∧ ViewVisible inp m) n) :
    CFootprint W g K n := by
  induction h with
  | ofKey hk => exact .ofKey hk.1
  | ofSpelling hs => exact .ofSpelling hs
  | step _ hedge ih =>
    refine .step ih ?_
    cases hedge with
    | ty hd hm =>
      dsimp only [viewScopedWorld] at hd
      split at hd
      · exact .ty hd hm
      · cases hd
    | defVal hd hs hk hm =>
      dsimp only [viewScopedWorld] at hd
      split at hd
      · exact .defVal hd hs hk hm
      · cases hd
    | recRuleCtor hd hk hmem =>
      dsimp only [viewScopedWorld] at hd
      split at hd
      · exact .recRuleCtor hd hk hmem
      · cases hd
    | recRuleRhs hd hk hmem hm =>
      dsimp only [viewScopedWorld] at hd
      split at hd
      · exact .recRuleRhs hd hk hmem hm
      · cases hd
    | ctorInduct hd hk =>
      dsimp only [viewScopedWorld] at hd
      split at hd
      · exact .ctorInduct hd hk
      · cases hd
    | recInduct hd hk =>
      dsimp only [viewScopedWorld] at hd
      split at hd
      · exact .recInduct hd hk
      · cases hd
    | indCtor hd hk hmem =>
      dsimp only [viewScopedWorld] at hd
      split at hd
      · exact .indCtor hd hk hmem
      · cases hd
    | indAll hd hk hmem =>
      dsimp only [viewScopedWorld] at hd
      split at hd
      · exact .indAll hd hk hmem
      · cases hd

private theorem cTermNames_nodes_agree {W : World} {L : LogicalWorld}
    (_hNA : ∀ i nd, W.node i = some nd → L.nodes i.val = some nd)
    (hNAI : ∀ i nd, L.nodes i.val = some nd → W.node i = some nd)
    {e c : U32} (h : CTermNames (fun x => L.nodes x.val) e c) : CTermNames W.node e c := by
  induction h with
  | const hc => exact .const (hNAI _ _ hc)
  | projOwner hc => exact .projOwner (hNAI _ _ hc)
  | projRecv hc _ ih => exact .projRecv (hNAI _ _ hc) ih
  | appL hc _ ih => exact .appL (hNAI _ _ hc) ih
  | appR hc _ ih => exact .appR (hNAI _ _ hc) ih
  | lamDom hc _ ih => exact .lamDom (hNAI _ _ hc) ih
  | lamBody hc _ ih => exact .lamBody (hNAI _ _ hc) ih
  | piDom hc _ ih => exact .piDom (hNAI _ _ hc) ih
  | piBody hc _ ih => exact .piBody (hNAI _ _ hc) ih
  | letTy hc _ ih => exact .letTy (hNAI _ _ hc) ih
  | letVal hc _ ih => exact .letVal (hNAI _ _ hc) ih
  | letBody hc _ ih => exact .letBody (hNAI _ _ hc) ih

/-- **View-Scoped `WorldAgreesC` Theorem:**
given global `WorldAgreesC W g K L` (where `L.B` may contain rows owned by non-imported modules),
whenever:
1. `hEdgeVis`: visible declarations are closed under `CRowEdge` (module import DAG closure),
2. `hProt`: visible safe fixed spellings are unshadowed (`visible_constant inp n = ok n`),
3. `hLitVis`: any literal/builtin support spelling bound in `L.B` that is used by visible rows is
   visible in `inp.views`, and
4. `hNatVis`: for any visible authorized native op, its referenced builtin rows are visible,
`WorldAgreesC` holds on the view-scoped world `viewScopedWorld inp W` and view-scoped safe binding
table `viewScopedBinding inp g L.B`, masking out every declaration owned by non-imported modules. -/
theorem worldAgreesC_view_scoped {inp : parse.Input} {W : World} {g : GenContextC}
    {K : U32 → Prop} {L : LogicalWorld}
    (hWA : WorldAgreesC W g K L)
    (hEdgeVis : ∀ n m, ViewVisible inp n → CRowEdge W n m → ViewVisible inp m)
    (hProt : ∀ sp ∈ fixedSpellings, ∀ n d,
      g.resolve sp = some n → W.decl n = some d → d.unsafe_ = false → d.partial_ = false →
      ViewVisible inp n → parse.views.Input.visible_constant inp n = Result.ok n)
    (hLitVis : ∀ sp,
      sp ∈ [`Nat, `Nat.zero, `Nat.succ, `Bool, `Bool.true, `Bool.false,
            `Char, `Char.ofNat, `List.nil, `List.cons, `String, `String.ofList] →
      ∀ n, g.resolve sp = some n → (L.B.support sp).isSome → ViewVisible inp n) :
    WorldAgreesC (viewScopedWorld inp W) g (fun n => K n ∧ ViewVisible inp n)
      (LogicalWorld.mk L.ζ L.E L.hE L.pre (viewScopedBinding inp g L.B) L.nodes L.srcLevels
        L.ps L.hnodup L.unsafe_ L.partial_) := by
  have hSuppKeep : ∀ sp, sp ∈ fixedSpellings → ∀ n d,
      g.resolve sp = some n → W.decl n = some d → d.unsafe_ = false → d.partial_ = false →
      ViewVisible inp n →
      ∀ occ, L.B.resolve n = some occ → L.B.support sp = some occ →
      (viewScopedBinding inp g L.B).support sp = some occ := by
    intro sp hsp n d hg hd hu hp hvis occ hres hsupp
    dsimp only [viewScopedBinding]
    rw [hg, hsupp]
    dsimp only
    simp only [hres, hvis, hProt sp hsp n d hg hd hu hp hvis, and_self, ↓reduceIte]
  have hLitKeep : ∀ sp,
      sp ∈ [`Nat, `Nat.zero, `Nat.succ, `Bool, `Bool.true, `Bool.false,
            `Char, `Char.ofNat, `List.nil, `List.cons, `String, `String.ofList] →
      ∀ occ, L.B.support sp = some occ → (viewScopedBinding inp g L.B).support sp = some occ := by
    intro sp hsp occ hsupp
    have hspFix : sp ∈ fixedSpellings := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
      rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    have hspAg := hWA.spellingsAgree sp hspFix
    cases hg : g.resolve sp with
    | none => rw [hg] at hspAg; rw [hspAg] at hsupp; cases hsupp
    | some n =>
      rw [hg] at hspAg
      dsimp only at hspAg
      cases hd : W.decl n with
      | none => rw [hd] at hspAg; rw [hspAg] at hsupp; cases hsupp
      | some d =>
        rw [hd] at hspAg
        dsimp only at hspAg
        by_cases hsf : d.unsafe_ = false ∧ d.partial_ = false
        · rw [ite_eq_left hsf] at hspAg
          obtain ⟨occ', hres', hsupp'⟩ := hspAg
          rw [hsupp'] at hsupp; cases Option.some.inj hsupp
          exact hSuppKeep sp hspFix n d hg hd hsf.1 hsf.2
            (hLitVis sp hsp n hg (by simp [hsupp'])) occ hres' hsupp'
        · rw [ite_eq_right hsf] at hspAg; rw [hspAg] at hsupp; cases hsupp
  have hLitKeep7 : ∀ sp, sp ∈ [`Nat.zero, `Nat.succ, `Char, `Char.ofNat, `List.nil, `List.cons, `String.ofList] →
      ∀ occ, L.B.support sp = some occ → (viewScopedBinding inp g L.B).support sp = some occ :=
    fun sp hsp => hLitKeep sp (by simp at hsp ⊢; tauto)
  have hLitN : ∀ sp, sp ∈ [`Nat.zero, `Nat.succ] → ∀ occ,
      L.B.support sp = some occ → (viewScopedBinding inp g L.B).support sp = some occ :=
    fun sp hsp => hLitKeep sp (by simp at hsp ⊢; tauto)
  refine
    { declSound := fun n d occ hd hres => by
        dsimp only [viewScopedWorld] at hd
        split at hd
        · rename_i hvis
          dsimp only [viewScopedBinding] at hres
          simp only [hvis, ↓reduceIte] at hres
          obtain ⟨rc, hnd, ty₀, u, hco, htyD, htyP, htyT, hInst, hDef, hInd, hCtor, hRec, hQuot⟩ :=
            hWA.declSound n d occ hd hres
          have hTyVis : ∀ c, CTermNames (fun x => L.nodes x.val) d.ty c → ViewVisible inp c :=
            fun c hm => hEdgeVis n c hvis (.ty hd (cTermNames_nodes_agree hWA.nodesAgree hWA.nodesAgreeInv hm))
          refine ⟨rc, hnd, ty₀, u, hco,
            exprDenotes_viewScoped hLitKeep7 htyD hTyVis,
            exprProjTeleOK_viewScoped htyP hTyVis,
            htyT, hInst, ?_, ?_, ?_, ?_, hQuot⟩
          · intro val hints hk hs
            obtain ⟨v₀, hvD, hvP, hvT, hvEq⟩ := hDef val hints hk hs
            have hValVis : ∀ c, CTermNames (fun x => L.nodes x.val) val c → ViewVisible inp c :=
              fun c hm => hEdgeVis n c hvis (.defVal hd hs hk (cTermNames_nodes_agree hWA.nodesAgree hWA.nodesAgreeInv hm))
            exact ⟨v₀, exprDenotes_viewScoped hLitKeep7 hvD hValVis,
              exprProjTeleOK_viewScoped hvP hValVis, hvT, hvEq⟩
          · intro np ni ctors rec refl nst all res idx hk
            obtain ⟨ι, η, sSort, dec, h1, h2, h3, h4, h5, ⟨hct, hctors⟩, h7, h8, h9, h10⟩ :=
              hInd np ni ctors rec refl nst all res idx hk
            refine ⟨ι, η, sSort, dec, h1, h2, h3, h4, h5, ⟨hct, fun j hj => ?_⟩, h7, h8, h9, h10⟩
            obtain ⟨occC, hresC, hcoC⟩ := hctors j hj
            have hCVis : ViewVisible inp (ctors.val[j]'hj) :=
              hEdgeVis n _ hvis (.indCtor hd hk (List.getElem_mem hj))
            exact ⟨occC, by dsimp only [viewScopedBinding]; simp only [hCVis, ↓reduceIte]; exact hresC, hcoC⟩
          · intro parent cparams fields hk
            obtain ⟨ι, η, sSort, c, occInd, h1, h2, h3, h4, h5, h6⟩ :=
              hCtor parent cparams fields hk
            have hIndVis : ViewVisible inp parent := hEdgeVis n parent hvis (.ctorInduct hd hk)
            exact ⟨ι, η, sSort, c, occInd, h1,
              by dsimp only [viewScopedBinding]; simp only [hIndVis, ↓reduceIte]; exact h2,
              h3, h4, h5, h6⟩
          · intro np ni nm nmin rules k ind hk
            obtain ⟨ι, η, sSort, dec, occInd, hpsLen, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
              hRec np ni nm nmin rules k ind hk
            have hIndVis : ViewVisible inp ind := hEdgeVis n ind hvis (.recInduct hd hk)
            refine ⟨ι, η, sSort, dec, occInd, hpsLen, h1, h2,
              by dsimp only [viewScopedBinding]; simp only [hIndVis, ↓reduceIte]; exact h3,
              h4, h5, h6, h7, h8, h9, fun r hmem => ?_⟩
            obtain ⟨c, occC, rhs₀, hnf, hrc, hcoC, hrD, hrP, hrTy, hrEq⟩ := h10 r hmem
            have hCtorVis : ViewVisible inp r.ctor := hEdgeVis n r.ctor hvis (.recRuleCtor hd hk hmem)
            have hRhsVis : ∀ c, CTermNames (fun x => L.nodes x.val) r.rhs c → ViewVisible inp c :=
              fun c hm => hEdgeVis n c hvis (.recRuleRhs hd hk hmem (cTermNames_nodes_agree hWA.nodesAgree hWA.nodesAgreeInv hm))
            exact ⟨c, occC, rhs₀, hnf,
              by dsimp only [viewScopedBinding]; simp only [hCtorVis, ↓reduceIte]; exact hrc,
              hcoC, exprDenotes_viewScoped hLitKeep7 hrD hRhsVis,
              exprProjTeleOK_viewScoped hrP hRhsVis, hrTy, hrEq⟩
        · cases hd
      resolveSafe := fun n occ hres => by
        dsimp only [viewScopedBinding] at hres
        split at hres
        · rename_i hvis
          obtain ⟨d, hd, hsafe⟩ := hWA.resolveSafe n occ hres
          exact ⟨d, by dsimp only [viewScopedWorld]; simp only [hvis, ↓reduceIte]; exact hd, hsafe⟩
        · cases hres
      resolvesSafeFoot := fun n d hfp hd hsafe => by
        dsimp only [viewScopedWorld] at hd
        split at hd
        · rename_i hvis
          obtain ⟨occ, hocc⟩ := hWA.resolvesSafeFoot n d (cFootprint_viewScoped_back hfp) hd hsafe
          exact ⟨occ, by dsimp only [viewScopedBinding]; simp only [hvis, ↓reduceIte]; exact hocc⟩
        · cases hd
      spellingsAgree := fun sp hsp => by
        have h0 := hWA.spellingsAgree sp hsp
        cases hg : g.resolve sp with
        | none =>
          simp only [hg] at h0 ⊢
          dsimp only [viewScopedBinding]; rw [hg]
        | some n =>
          simp only [hg] at h0 ⊢
          dsimp only [viewScopedWorld]
          by_cases hvis : ViewVisible inp n
          · simp only [hvis, ↓reduceIte]
            cases hd : W.decl n with
            | none =>
              simp only [hd] at h0 ⊢
              dsimp only [viewScopedBinding]; rw [hg, h0]
            | some d =>
              simp only [hd] at h0 ⊢
              by_cases hsafe : d.unsafe_ = false ∧ d.partial_ = false
              · rw [ite_eq_left hsafe] at h0 ⊢
                obtain ⟨occ, hres, hsupp⟩ := h0
                exact ⟨occ, by dsimp only [viewScopedBinding]; simp only [hvis, ↓reduceIte]; exact hres,
                  hSuppKeep sp hsp n d hg hd hsafe.1 hsafe.2 hvis occ hres hsupp⟩
              · rw [ite_eq_right hsafe] at h0 ⊢
                dsimp only [viewScopedBinding]; rw [hg, h0]
          · simp only [hvis, ↓reduceIte]
            dsimp only [viewScopedBinding]
            rw [hg]
            cases L.B.support sp with
            | none => rfl
            | some occ =>
              simp only [hvis, false_and, and_false, ↓reduceIte]
      knownMatch :=
        ⟨hWA.knownMatch.nat, hWA.knownMatch.nat_zero, hWA.knownMatch.nat_succ,
         hWA.knownMatch.string, hWA.knownMatch.string_of_list, hWA.knownMatch.char_,
         hWA.knownMatch.char_of_nat, hWA.knownMatch.list, hWA.knownMatch.list_nil,
         hWA.knownMatch.list_cons, hWA.knownMatch.bool_true, hWA.knownMatch.bool_false,
         hWA.knownMatch.eager_reduce, hWA.knownMatch.and_⟩
      nodesAgree := hWA.nodesAgree
      nodesAgreeInv := hWA.nodesAgreeInv
      ctorCoordKind := fun n d occ {ι} η sSort c hd hres hco => by
        unfold viewScopedWorld at hd
        dsimp only at hd
        split at hd
        · rename_i hvis
          dsimp only [viewScopedBinding] at hres
          simp only [hvis, ↓reduceIte] at hres
          exact hWA.ctorCoordKind n d occ η sSort c hd hres hco
        · cases hd
      srcLevelsAgree := hWA.srcLevelsAgree
      levelsAgree := hWA.levelsAgree
      reservedBuiltins := by
        obtain ⟨hNat, hZ, hS, hBool, hStr⟩ := hWA.reservedBuiltins
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro n d hg hd hsafe
          dsimp only [viewScopedWorld] at hd
          split at hd
          · obtain ⟨natT, hC, hN⟩ := hNat n d hg hd hsafe
            exact ⟨natT, litC_viewScoped (hLitKeep `Nat (by simp)) hC, fun k => by
              obtain ⟨t, ht, hty⟩ := hN k
              exact ⟨t, litN_viewScoped hLitN ht, hty⟩⟩
          · cases hd
        · intro n d hg hd hsafe
          dsimp only [viewScopedWorld] at hd
          split at hd
          · obtain ⟨t, ht⟩ := hZ n d hg hd hsafe
            exact ⟨t, litC_viewScoped (hLitKeep `Nat.zero (by simp)) ht⟩
          · cases hd
        · intro n d hg hd hsafe
          dsimp only [viewScopedWorld] at hd
          split at hd
          · obtain ⟨t, ht⟩ := hS n d hg hd hsafe
            exact ⟨t, litC_viewScoped (hLitKeep `Nat.succ (by simp)) ht⟩
          · cases hd
        · intro n d hg hd hsafe
          dsimp only [viewScopedWorld] at hd
          split at hd
          · obtain ⟨bT, bt, bf, h1, h2, h3, h4, h5⟩ := hBool n d hg hd hsafe
            exact ⟨bT, bt, bf, litC_viewScoped (hLitKeep `Bool (by simp)) h1,
              litC_viewScoped (hLitKeep `Bool.true (by simp)) h2,
              litC_viewScoped (hLitKeep `Bool.false (by simp)) h3, h4, h5⟩
          · cases hd
        · intro ofL hofL
          have hofL0 : litC L.E L.B `String.ofList List.nil = some ofL := by
            unfold litC at hofL ⊢
            dsimp only [viewScopedBinding] at hofL
            cases hg : g.resolve `String.ofList with
            | none => simp [hg] at hofL
            | some n =>
              cases hs : L.B.support `String.ofList with
              | none => simp [hg, hs] at hofL
              | some occ =>
                simp only [hg, hs] at hofL
                split at hofL
                · exact hofL
                · cases hofL
          obtain ⟨strT, A, h1, h2⟩ := hStr ofL hofL0
          exact ⟨strT, A, litC_viewScoped (hLitKeep `String (by simp)) h1, h2⟩
      nativeSound := fun cname op x y r occ rc hcls hnop hauth hnr hres hco => by
        dsimp only [viewScopedWorld] at hauth
        obtain ⟨hvis, hauth0⟩ := hauth
        dsimp only [viewScopedBinding] at hres
        simp only [hvis, ↓reduceIte] at hres
        have hClsEq : ∀ {m}, ViewVisible inp m → (viewScopedWorld inp W).cls m = W.cls m := fun hvm => by
          unfold World.cls viewScopedWorld; dsimp only; simp only [hvm, ↓reduceIte]
        have hcls0 : W.ClassIs cname .Definition := ⟨(hClsEq hvis).symm.trans hcls.1, hcls.2⟩
        have hnr0 : NativeResult W op x y r ∧
            (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil → ViewVisible inp bname) := by
          have hRS : ∀ {s b}, (viewScopedWorld inp W).ReservedSafe s b →
              W.ReservedSafe s b ∧ ViewVisible inp b := by
            intro s b ⟨h1, d, hd, hsf⟩
            dsimp only [viewScopedWorld] at hd
            split at hd
            · rename_i hvb; exact ⟨⟨h1, d, hd, hsf⟩, hvb⟩
            · cases hd
          have hNamed : ∀ {s b}, (viewScopedWorld inp W).ReservedSafe s b →
              (viewScopedWorld inp W).Named b List.nil r →
              (∃ b', W.ReservedSafe s b' ∧ W.Named b' List.nil r) ∧
              (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil → ViewVisible inp bname) := by
            intro s b hrs ⟨c, hcf, hce⟩
            obtain ⟨hrs0, hvb⟩ := hRS hrs
            have hcf0 : W.ClassFits b c := by
              rcases hcf with rfl | rfl
              · exact .inl (hClsEq hvb)
              · exact .inr rfl
            refine ⟨⟨b, hrs0, c, hcf0, hce⟩, fun bname cls hreq => ?_⟩
            rw [hreq] at hce; cases hce; exact hvb
          unfold NativeResult at hnr ⊢
          cases op with
          | Beq =>
            by_cases hxy : (x == y) = true
            · simp only [hxy, ↓reduceIte] at hnr ⊢
              obtain ⟨b, hrs, hn⟩ := hnr; exact hNamed hrs hn
            · simp only [hxy] at hnr ⊢
              obtain ⟨b, hrs, hn⟩ := hnr; exact hNamed hrs hn
          | Ble =>
            by_cases hxy : x ≤ y
            · simp only [hxy, ↓reduceIte] at hnr ⊢
              obtain ⟨b, hrs, hn⟩ := hnr; exact hNamed hrs hn
            · simp only [hxy, ↓reduceIte] at hnr ⊢
              obtain ⟨b, hrs, hn⟩ := hnr; exact hNamed hrs hn
          | _ => exact ⟨hnr, fun _ _ hr => by rw [hnr] at hr; cases hr⟩
        obtain ⟨h', a', b', T, r', h1, h2, h3, h4, h5, h6⟩ :=
          hWA.nativeSound cname op x y r occ rc hcls0 hnop hauth0 hnr0.1 hres hco
        refine ⟨h', a', b', T, r', h1, litN_viewScoped hLitN h2, litN_viewScoped hLitN h3,
          fun z hz => litN_viewScoped hLitN (h4 z hz),
          fun bname cls hb => ?_, h6⟩
        obtain ⟨bocc, brc, hbr, hbc, hbd⟩ := h5 bname cls hb
        exact ⟨bocc, brc, by dsimp only [viewScopedBinding]; simp only [hnr0.2 bname cls hb, ↓reduceIte]; exact hbr, hbc, hbd⟩
      propProjMotiveOK := hWA.propProjMotiveOK }

/-! #### `SpellingNames`, `EffectiveCtx`, `BindingTableAtView` Construction, and `M4InputCoupled` -/

/-- `names` records the exact `parse.views.Input.spelling inp` resolution for every entry of
`synthetic.SPELLINGS` (`parse/views.rs:806-809`). -/
def SpellingNames (inp : parse.Input) (names : Array (Option U32) 120#usize) : Prop :=
  ∀ (i : Nat) (text : Str),
    synthetic.SPELLINGS.val[i]? = some text →
    ∃ o, names.val[i]? = some o ∧ parse.views.Input.spelling inp text = Result.ok o

theorem spellingNames_unique {inp : parse.Input} {n₁ n₂ : Array (Option U32) 120#usize}
    (h₁ : SpellingNames inp n₁) (h₂ : SpellingNames inp n₂) : n₁ = n₂ := by
  apply Std.Array.ext
  apply List.ext_getElem
  · rw [n₁.property, n₂.property]
  · intro i hlt1 hlt2
    have hSpLen : synthetic.SPELLINGS.val.length = 120 := synthetic.SPELLINGS.property
    have hltSp : i < synthetic.SPELLINGS.val.length := by
      have h1 : n₁.val.length = 120 := n₁.property
      omega
    obtain ⟨o₁, ho₁, hsp₁⟩ := h₁ i (synthetic.SPELLINGS.val[i]'hltSp) (List.getElem?_eq_getElem hltSp)
    obtain ⟨o₂, ho₂, hsp₂⟩ := h₂ i (synthetic.SPELLINGS.val[i]'hltSp) (List.getElem?_eq_getElem hltSp)
    have hoeq : o₁ = o₂ := Result.ok_injective (hsp₁.symm.trans hsp₂)
    have hg1 : n₁.val[i] = o₁ := Option.some.inj ((List.getElem?_eq_getElem hlt1).symm.trans ho₁)
    have hg2 : n₂.val[i] = o₂ := Option.some.inj ((List.getElem?_eq_getElem hlt2).symm.trans ho₂)
    rw [hg1, hg2, hoeq]

theorem spellingNames_congr {inp₁ inp₂ : parse.Input} {names : Array (Option U32) 120#usize}
    (hEq : ∀ text, parse.views.Input.spelling inp₂ text = parse.views.Input.spelling inp₁ text)
    (h : SpellingNames inp₁ names) : SpellingNames inp₂ names := by
  intro i text ht
  obtain ⟨o, ho, hsp⟩ := h i text ht
  exact ⟨o, ho, (hEq text).trans hsp⟩

/-- `synthetic.Context.new` produces `live = false`, `names = names`, and `known` determined purely
by `names` (independent of `generation`). -/
theorem context_new_fields_det {g₁ g₂ : U64} {names : Array (Option U32) 120#usize}
    {c₁ c₂ : synthetic.Context}
    (h₁ : synthetic.Context.new g₁ names = Result.ok c₁)
    (h₂ : synthetic.Context.new g₂ names = Result.ok c₂) :
    c₁.live = false ∧ c₂.live = false ∧ c₁.names = names ∧ c₂.names = names ∧ c₁.known = c₂.known := by
  unfold synthetic.Context.new at h₁ h₂
  obtain ⟨k₁, hk₁, h₁⟩ := bind_eq_ok h₁
  obtain ⟨k₂, hk₂, h₂⟩ := bind_eq_ok h₂
  cases Result.ok_injective h₁
  cases Result.ok_injective h₂
  exact ⟨rfl, rfl, rfl, rfl, Result.ok_injective (hk₁.symm.trans hk₂)⟩

/-- Dead contexts with identical `names` and `known` resolve every spelling identically and induce
the exact same `staticWorld`. -/
theorem staticWorld_eq_of_context_names_eq {t : term.Terms} {ev : env.Environment}
    {c₁ c₂ : synthetic.Context}
    (hl₁ : c₁.live = false) (hl₂ : c₂.live = false)
    (hn : c₁.names = c₂.names) (hk : c₁.known = c₂.known) :
    staticWorld t ev c₁ c₁.known = staticWorld t ev c₂ c₂.known := by
  have hres : ∀ text, synthetic.resolve ev c₁ text = synthetic.resolve ev c₂ text := fun text => by
    unfold synthetic.resolve
    congr 1; funext o
    simp only [hl₁, hl₂, Bool.false_eq_true, ↓reduceIte]
    cases o with
    | none => rfl
    | some idx =>
      unfold core.option.Option.and_then
        synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32
        synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once
      dsimp only; rw [hn]
  have hnm : ∀ n, NativeMatch t ev c₁ n ↔ NativeMatch t ev c₂ n := fun n =>
    ⟨NativeMatch.mono_ctx (ArenaExtends.refl _) (ArenaExtends.refl _)
       (IndexExtends.of_extends (ArenaExtends.refl _)) (IndexExtends.of_extends (ArenaExtends.refl _))
       (fun text m hr => (hres text).symm.trans hr) (fun _ _ hd => hd),
     NativeMatch.mono_ctx (ArenaExtends.refl _) (ArenaExtends.refl _)
       (IndexExtends.of_extends (ArenaExtends.refl _)) (IndexExtends.of_extends (ArenaExtends.refl _))
       (fun text m hr => (hres text).trans hr) (fun _ _ hd => hd)⟩
  unfold staticWorld
  rw [hk]
  congr 1
  funext n
  exact propext (and_congr_right fun _ => hnm n)

/-- Effective dead context invariant for `inp` (`parse/views.rs:803-818`, `parse/transaction.rs:594-598`):
- When `inp.context_reset = false`, `ctx = inp.context`.
- When `inp.context_reset = true`, `ctx` is the spelling-resolved dead context produced by
  `synthetic.Context.new ctx.generation ctx.names` from `parse.views.Input.spelling inp` — uniquely
  pinning `ctx.names`, `ctx.known`, and `staticWorld inp.t inp.env ctx ctx.known`. -/
def EffectiveCtx (inp : parse.Input) (ctx : synthetic.Context) : Prop :=
  ctx.live = false ∧
  ctx.generation.val ≤ inp.generations.val ∧
  (inp.context_reset = false → ctx = inp.context) ∧
  (inp.context_reset = true →
    SpellingNames inp ctx.names ∧
    synthetic.Context.new ctx.generation ctx.names = Result.ok ctx)

/-- `inp.context` is synchronized with `parse.views.Input.spelling inp` (holds after `Input.new`,
`views.Input.context`, and any operation preserving spellings). -/
def ContextSynced (inp : parse.Input) : Prop :=
  SpellingNames inp inp.context.names ∧
  synthetic.Context.new inp.context.generation inp.context.names = Result.ok inp.context

theorem EffectiveCtx.of_eq {inp : parse.Input}
    (hNoReset : inp.context_reset = false)
    (hlive : inp.context.live = false)
    (hgenLe : inp.context.generation.val ≤ inp.generations.val) :
    EffectiveCtx inp inp.context :=
  ⟨hlive, hgenLe, fun _ => rfl, fun h => by rw [hNoReset] at h; cases h⟩

theorem EffectiveCtx.of_synced {inp : parse.Input}
    (hlive : inp.context.live = false)
    (hgenLe : inp.context.generation.val ≤ inp.generations.val)
    (hSync : ContextSynced inp) :
    EffectiveCtx inp inp.context :=
  ⟨hlive, hgenLe, fun _ => rfl, fun _ => hSync⟩

theorem EffectiveCtx.of_reset {inp : parse.Input} {ctx : synthetic.Context}
    (hReset : inp.context_reset = true)
    (hgenLe : ctx.generation.val ≤ inp.generations.val)
    (hSp : SpellingNames inp ctx.names)
    (hNew : synthetic.Context.new ctx.generation ctx.names = Result.ok ctx) :
    EffectiveCtx inp ctx :=
  ⟨(context_new_fields_det hNew hNew).1, hgenLe,
   (fun h => by rw [hReset] at h; cases h), fun _ => ⟨hSp, hNew⟩⟩

/-- **Uniqueness of `staticWorld` under `EffectiveCtx`:** any two contexts satisfying
`EffectiveCtx inp` determine the exact same `staticWorld inp.t inp.env ctx ctx.known`
(even when `inp.context_reset = true`). -/
theorem effectiveCtx_staticWorld_unique {inp : parse.Input} {c₁ c₂ : synthetic.Context}
    (h₁ : EffectiveCtx inp c₁) (h₂ : EffectiveCtx inp c₂) :
    staticWorld inp.t inp.env c₁ c₁.known = staticWorld inp.t inp.env c₂ c₂.known := by
  cases hcr : inp.context_reset with
  | false =>
    rw [h₁.2.2.1 hcr, h₂.2.2.1 hcr]
  | true =>
    obtain ⟨hsp₁, hnew₁⟩ := h₁.2.2.2 hcr
    obtain ⟨hsp₂, hnew₂⟩ := h₂.2.2.2 hcr
    have hnEq : c₁.names = c₂.names := spellingNames_unique hsp₁ hsp₂
    rw [hnEq] at hnew₁
    obtain ⟨hl₁, hl₂, _, _, hkEq⟩ := context_new_fields_det hnew₁ hnew₂
    exact staticWorld_eq_of_context_names_eq hl₁ hl₂ hnEq hkEq

private theorem cmpByteList_eq_framing : ∀ (a b : List U8), StdModel.cmpByteList a b = .eq → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [StdModel.cmpByteList] at h
  | _ :: _, [], h => by simp [StdModel.cmpByteList] at h
  | a :: xs, b :: ys, h => by
    unfold StdModel.cmpByteList at h
    split at h
    · cases h
    · split at h
      · cases h
      · have hab : a = b := UScalar.eq_of_val_eq (by omega)
        rw [hab, cmpByteList_eq_framing xs ys h]

private theorem binarySearchAux_ok_eq_framing {T : Type _} {cmp : T → T → Result Ordering}
    (hEq : ∀ a b, cmp a b = Result.ok .eq → a = b) (xs : List T) (target : T) :
    ∀ fuel lo hi idx, StdModel.binarySearchAux cmp xs target fuel lo hi = Result.ok (.Ok idx) →
      xs[idx]? = some target
  | 0, _, _, _, h => by simp [StdModel.binarySearchAux] at h
  | fuel + 1, lo, hi, idx, h => by
    unfold StdModel.binarySearchAux at h
    split at h
    · cases Result.ok_injective h
    · dsimp only at h
      cases hget : xs[lo + (hi - lo) / 2]? with
      | none => rw [hget] at h; cases Result.ok_injective h
      | some v =>
        rw [hget] at h
        obtain ⟨ord, hord, h⟩ := bind_eq_ok h
        cases ord with
        | eq =>
          cases core.result.Result.Ok.inj (Result.ok_injective h)
          rw [hget, hEq v target hord]
        | lt => exact binarySearchAux_ok_eq_framing hEq xs target fuel _ hi idx h
        | gt => exact binarySearchAux_ok_eq_framing hEq xs target fuel lo _ idx h

private theorem binarySearchAux_total_framing {T : Type _} {cmp : T → T → Result Ordering}
    (hTot : ∀ a b, ∃ ord, cmp a b = Result.ok ord) (xs : List T) (target : T) :
    ∀ fuel lo hi, lo ≤ xs.length → hi ≤ xs.length →
      ∃ r, StdModel.binarySearchAux cmp xs target fuel lo hi = Result.ok r ∧
        (∀ k, r = .Ok k → k < xs.length) ∧ (∀ k, r = .Err k → k ≤ xs.length)
  | 0, lo, _, hlo, _ => ⟨.Err lo, rfl, (fun _ h => by cases h), fun _ h => by cases h; exact hlo⟩
  | fuel + 1, lo, hi, hlo, hhi => by
    unfold StdModel.binarySearchAux
    by_cases hge : lo ≥ hi
    · exact ⟨.Err lo, by simp [hge], (fun _ h => by cases h), fun _ h => by cases h; exact hlo⟩
    · simp only [hge, ↓reduceIte]
      have hmid : lo + (hi - lo) / 2 < xs.length := by omega
      rw [List.getElem?_eq_getElem hmid]
      dsimp only
      obtain ⟨ord, hord⟩ := hTot (xs[lo + (hi - lo) / 2]'hmid) target
      rw [hord, bind_ok]
      cases ord with
      | eq => exact ⟨.Ok (lo + (hi - lo) / 2), rfl, (fun _ h => by cases h; exact hmid), fun _ h => by cases h⟩
      | lt => exact binarySearchAux_total_framing hTot xs target fuel _ hi (by omega) hhi
      | gt => exact binarySearchAux_total_framing hTot xs target fuel lo _ hlo (by omega)

theorem synthetic_position_some_framing {text : Str} {idx : Usize}
    (h : synthetic.position text = Result.ok (some idx)) :
    synthetic.SPELLINGS.val[idx.val]? = some text := by
  unfold synthetic.position at h
  simp only [lift, bind_ok] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  unfold core.result.Result.ok at h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok idx0 =>
    cases Option.some.inj (Result.ok_injective h)
    unfold core.slice.Slice.binary_search at hr
    obtain ⟨r0, hr0, hr⟩ := bind_eq_ok hr
    cases r0 with
    | Err _ =>
      dsimp only at hr
      split at hr
      · cases Result.ok_injective hr
      · simp at hr
    | Ok k =>
      dsimp only at hr
      split at hr
      · cases core.result.Result.Ok.inj (Result.ok_injective hr)
        have hStrCmp : ∀ a b : Str,
            (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp a b = Result.ok .eq → a = b := by
          intro a b hab
          unfold Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd.cmp at hab
          exact (Slice.eq_iff a b).mpr (cmpByteList_eq_framing a.val b.val (Result.ok_injective hab))
        have h0 := binarySearchAux_ok_eq_framing hStrCmp _ text _ _ _ k hr0
        simpa [Array.to_slice, UScalar.ofNatCore] using h0
      · simp at hr

theorem synthetic_position_total_framing (text : Str) :
    ∃ o, synthetic.position text = Result.ok o ∧ ∀ idx, o = some idx → idx.val < 120 := by
  unfold synthetic.position
  simp only [lift, bind_ok]
  unfold core.slice.Slice.binary_search
  have hStrTot : ∀ a b : Str, ∃ ord, (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp a b = Result.ok ord :=
    fun a b => ⟨StdModel.cmpByteList a.val b.val, rfl⟩
  have hLen : (Array.to_slice synthetic.SPELLINGS).val.length = 120 := by
    simp [Array.to_slice]
  obtain ⟨r0, hr0, hOk, hErr⟩ := binarySearchAux_total_framing hStrTot
    (Array.to_slice synthetic.SPELLINGS).val text _ 0 _ (Nat.zero_le _) (le_refl _)
  rw [hr0, bind_ok]
  have hMax : 120 < 2 ^ UScalarTy.Usize.numBits := by
    have h32 : 32 ≤ UScalarTy.Usize.numBits := by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
    have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) h32
    omega
  cases r0 with
  | Ok k =>
    have hlt : k < 120 := hLen ▸ hOk k rfl
    have hltB : k < 2 ^ UScalarTy.Usize.numBits := Nat.lt_trans hlt hMax
    refine ⟨some (UScalar.ofNatCore k hltB), ?_, fun _ h => by cases Option.some.inj h; exact hlt⟩
    dsimp only
    rw [dite_eq_left hltB, bind_ok]
    rfl
  | Err k =>
    have hle : k ≤ 120 := hLen ▸ hErr k rfl
    have hltB : k < 2 ^ UScalarTy.Usize.numBits := Nat.lt_of_le_of_lt hle hMax
    refine ⟨none, ?_, fun _ h => by cases h⟩
    dsimp only
    rw [dite_eq_left hltB, bind_ok]
    rfl

theorem synthetic_resolve_eq_context_new_call_framing {ev : env.Environment}
    {gen : U64} {names : Array (Option U32) 120#usize} {k0 : nbe.Known} {text : Str} :
    synthetic.resolve ev { generation := gen, names := names, known := k0, live := false } text =
    synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call names text := by
  unfold synthetic.resolve
    synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1

theorem knownOK_of_context_new_framing {ev : env.Environment} {gen : U64}
    {names : Array (Option U32) 120#usize} {c : synthetic.Context}
    (hc : synthetic.Context.new gen names = Result.ok c) :
    c.live = false ∧ c.generation = gen ∧ c.names = names ∧ KnownOK ev c c.known := by
  unfold synthetic.Context.new at hc
  obtain ⟨k0, hk0, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hc
  unfold nbe.Known.resolved at hk0
  obtain ⟨o0, ho0, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o1, ho1, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o2, ho2, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o3, ho3, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o4, ho4, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o5, ho5, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o6, ho6, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o7, ho7, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o8, ho8, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o9, ho9, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o10, ho10, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o11, ho11, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o12, ho12, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o13, ho13, hk0⟩ := bind_eq_ok hk0
  cases Result.ok_injective hk0
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro slot text hmem
  simp only [knownSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rw [synthetic_resolve_eq_context_new_call_framing]
  · exact ho0
  · exact ho1
  · exact ho2
  · exact ho3
  · exact ho4
  · exact ho5
  · exact ho6
  · exact ho7
  · exact ho8
  · exact ho9
  · exact ho10
  · exact ho11

theorem synthetic_context_new_total (gen : U64) (names : Array (Option U32) 120#usize) :
    ∃ c, synthetic.Context.new gen names = Result.ok c := by
  have hCall : ∀ text, ∃ o,
      synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call names text =
        Result.ok o := fun text => by
    unfold synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
    obtain ⟨o, ho, hlt⟩ := synthetic_position_total_framing text
    rw [ho, bind_ok]
    cases o with
    | none => exact ⟨none, rfl⟩
    | some idx =>
      have hi : idx.val < names.val.length := by rw [names.property]; exact hlt idx rfl
      refine ⟨names.val[idx.val]'hi, ?_⟩
      unfold core.option.Option.and_then
        synthetic.Context.new.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32
        synthetic.Context.new.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once
        Array.index_usize
      dsimp only
      have hget : names[idx]? = some (names.val[idx.val]'hi) := List.getElem?_eq_getElem hi
      rw [hget]
  unfold synthetic.Context.new nbe.Known.resolved
  obtain ⟨o0, h0⟩ := hCall (toStr "Nat")
  obtain ⟨o1, h1⟩ := hCall (toStr "Nat.zero")
  obtain ⟨o2, h2⟩ := hCall (toStr "Nat.succ")
  obtain ⟨o3, h3⟩ := hCall (toStr "String")
  obtain ⟨o4, h4⟩ := hCall (toStr "String.ofList")
  obtain ⟨o5, h5⟩ := hCall (toStr "Char")
  obtain ⟨o6, h6⟩ := hCall (toStr "Char.ofNat")
  obtain ⟨o7, h7⟩ := hCall (toStr "List")
  obtain ⟨o8, h8⟩ := hCall (toStr "List.nil")
  obtain ⟨o9, h9⟩ := hCall (toStr "List.cons")
  obtain ⟨o10, h10⟩ := hCall (toStr "Bool.true")
  obtain ⟨o11, h11⟩ := hCall (toStr "Bool.false")
  obtain ⟨o12, h12⟩ := hCall nbe.EAGER_REDUCE_NAME
  obtain ⟨o13, h13⟩ := hCall (toStr "And")
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, bind_ok]
  exact ⟨_, rfl⟩

/-- Construct a fresh spelling-resolved `EffectiveCtx` together with `EnvOK` and `KnownOK` for any
input with `context_reset = true` whenever `parse.views.Input.spelling` is total on `SPELLINGS`. -/
theorem exists_effectiveCtx_of_spelling_total {inp : parse.Input} {ctx₀ : synthetic.Context}
    {rows : U32 → Option env.Decl}
    (hReset : inp.context_reset = true)
    (hnt : NameTablesOK inp.env)
    (hE : EnvOK inp.t inp.env ctx₀ rows)
    (hTot : ∀ (i : Nat) (text : Str), synthetic.SPELLINGS.val[i]? = some text →
      ∃ o, parse.views.Input.spelling inp text = Result.ok o) :
    ∃ ctx, EffectiveCtx inp ctx ∧ EnvOK inp.t inp.env ctx rows ∧ KnownOK inp.env ctx ctx.known := by
  classical
  have hLen : synthetic.SPELLINGS.val.length = 120 := synthetic.SPELLINGS.property
  let fn : Fin 120 → Option U32 := fun i =>
    let hlt : i.val < synthetic.SPELLINGS.val.length := hLen.symm ▸ i.isLt
    (hTot i.val (synthetic.SPELLINGS.val[i.val]'hlt) (List.getElem?_eq_getElem hlt)).choose
  let names : Array (Option U32) 120#usize := Array.make 120#usize (List.ofFn fn) (by rw [List.length_ofFn]; rfl)
  have hSp : SpellingNames inp names := by
    intro i text ht
    have hlt : i < synthetic.SPELLINGS.val.length := (List.getElem?_eq_some_iff.mp ht).1
    have hlt120 : i < 120 := hLen ▸ hlt
    have hteq : synthetic.SPELLINGS.val[i]'hlt = text := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans ht)
    refine ⟨fn ⟨i, hlt120⟩, ?_, ?_⟩
    · dsimp only [names]
      rw [Array.make_val, List.getElem?_ofFn]
      simp [hlt120]
    · have hspec := (hTot i (synthetic.SPELLINGS.val[i]'hlt) (List.getElem?_eq_getElem hlt)).choose_spec
      simpa [fn, hteq] using hspec
  obtain ⟨c, hc⟩ := synthetic_context_new_total 0#u64 names
  obtain ⟨hcl, hcgen, hcn, hck⟩ := knownOK_of_context_new_framing (ev := inp.env) hc
  have hEc : EnvOK inp.t inp.env c rows :=
    { hE with
      reservedNamed := fun text n _ hres => by
        unfold synthetic.resolve at hres
        obtain ⟨o, ho, hres⟩ := bind_eq_ok hres
        rw [hcl] at hres
        simp only [Bool.false_eq_true, ↓reduceIte] at hres
        cases o with
        | none => unfold core.option.Option.and_then at hres; cases Result.ok_injective hres
        | some idx =>
          unfold core.option.Option.and_then
            synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32
            synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once at hres
          dsimp only at hres
          rw [hcn] at hres
          have hget : names.val[idx.val]? = some (some n) := by
            unfold Array.index_usize at hres
            split at hres
            · simp at hres
            · rename_i v hv; cases Result.ok_injective hres; exact hv
          have hpos := synthetic_position_some_framing ho
          obtain ⟨o', ho', hsp'⟩ := hSp idx.val text hpos
          rw [hget] at ho'
          cases Option.some.inj ho'
          exact hnt.2.2.2.2.2.1 text n ((input_spelling_iff hE text n).mp hsp').1 }
  exact ⟨c, EffectiveCtx.of_reset hReset (by rw [hcgen]; exact Nat.zero_le _) (by rw [hcn]; exact hSp)
    (by rw [hcgen, hcn]; exact hc), hEc, hck⟩

/-- Under `EnvOK` and `ViewsMapsTotal`, `parse.views.Input.spelling` is total on every string. -/
theorem spelling_total_of_mapsTotal {inp : parse.Input} {ctx₀ : synthetic.Context}
    {rows : U32 → Option env.Decl}
    (hE : EnvOK inp.t inp.env ctx₀ rows) (hTot : ViewsMapsTotal inp) (text : Str) :
    ∃ o, parse.views.Input.spelling inp text = Result.ok o := by
  obtain ⟨hLocFlat, hNmTot, hOwTot, hCloTot, _⟩ := hTot
  unfold parse.views.Input.spelling env.Environment.impl.name_map
  simp only [alloc.sync.Arc.deref, bind_ok]
  obtain ⟨oNm, hoNm⟩ := hNmTot text
  simp only [nameGet, alloc.sync.Arc.deref] at hoNm
  rw [hoNm, bind_ok]
  cases oNm with
  | none => exact ⟨none, rfl⟩
  | some val =>
    obtain ⟨oL, hoL⟩ := mapGetU32_total_of_flat_none hLocFlat val
    have hvc : ∃ vis, parse.views.Input.visible_constant inp val = Result.ok vis := by
      unfold parse.views.Input.visible_constant
      obtain ⟨len, hlen⟩ := mapLenU32_total inp.views.«local»
      unfold mapLenU32 at hlen; rw [hlen, bind_ok]
      split
      · exact ⟨val, rfl⟩
      · unfold mapGetU32 at hoL; rw [hoL, bind_ok]
        cases oL with
        | none => exact ⟨val, by simp [core.option.OptionShared0T.copied, core.option.Option.unwrap_or]⟩
        | some c => exact ⟨c, by simp [core.option.OptionShared0T.copied, core.option.Option.unwrap_or]⟩
    obtain ⟨vis, hvis⟩ := hvc
    dsimp only
    rw [hvis, bind_ok]
    by_cases hveq : vis = val
    · subst hveq
      simp only [↓reduceIte, env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok]
      have hck : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
          inp.env.decls vis = Result.ok (rows vis).isSome := by
        unfold storage.Map.contains_key
        have hm := hE.table.map vis; unfold lookupDeclInMap at hm
        rw [hm, bind_ok]; cases rows vis <;> rfl
      rw [hck, bind_ok]
      cases (rows vis).isSome with
      | false => exact ⟨none, rfl⟩
      | true =>
        simp only [↓reduceIte]
        have hVisTot : ∃ b, parse.views.ModuleViews.visible inp.views vis = Result.ok b := by
          unfold parse.views.ModuleViews.visible
          cases hcur : inp.views.current with
          | none => exact ⟨true, rfl⟩
          | some cur =>
            dsimp only
            obtain ⟨oOw, hoOw⟩ := hOwTot vis
            unfold mapGetU32 at hoOw; rw [hoOw, bind_ok]
            cases oOw with
            | none => exact ⟨true, rfl⟩
            | some ow =>
              unfold parse.views.ModuleViews.includes
              simp only [lift, bind_ok]
              obtain ⟨cl, hcl⟩ := hCloTot cur hcur
              rw [hcl, bind_ok]
              obtain ⟨q, hq, _⟩ := UScalar.div_spec (UScalar.cast .Usize ow) (y := 64#usize) (by decide)
              rw [hq, bind_ok]
              unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
              simp only [bind_ok]
              cases hclg : (alloc.vec.Vec.deref cl).val[q.val]? with
              | none => exact ⟨false, rfl⟩
              | some word =>
                unfold core.option.Option.is_some_and
                  parse.views.ModuleViews.includes.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool
                  parse.views.ModuleViews.includes.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool.call_once
                dsimp only
                have hrem : ∃ r, ow % 64#u32 = Result.ok r ∧ r.val < 64 := by
                  change ∃ r, UScalar.rem ow 64#u32 = Result.ok r ∧ r.val < 64
                  unfold UScalar.rem
                  have h64 : (64#u32).val = 64 := rfl
                  split
                  · refine ⟨_, rfl, ?_⟩
                    have hmod : (BitVec.umod ow.bv (64#u32).bv).toNat = ow.val % (64#u32).val :=
                      BitVec.toNat_umod
                    change (BitVec.umod ow.bv (64#u32).bv).toNat < 64
                    rw [hmod, h64]; exact Nat.mod_lt _ (by omega)
                  · rename_i h0; simp [h64] at h0
                obtain ⟨r, hr, hrlt⟩ := hrem
                rw [hr, bind_ok]
                have hshl : ∃ w, 1#u64 <<< r = Result.ok w := by
                  change ∃ w, UScalar.shiftLeft 1#u64 r.val = Result.ok w
                  unfold UScalar.shiftLeft
                  have hlt : r.val < UScalarTy.U64.numBits := hrlt
                  simp only [hlt, ↓reduceIte]
                  exact ⟨_, rfl⟩
                obtain ⟨w, hw⟩ := hshl
                rw [hw, bind_ok]
                unfold Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand
                simp only [bind_ok]
                exact ⟨_, rfl⟩
        obtain ⟨b, hb⟩ := hVisTot
        rw [hb, bind_ok]
        cases b <;> exact ⟨_, rfl⟩
    · simp only [hveq, ↓reduceIte]; exact ⟨none, rfl⟩

/-- Construct a spelling-resolved `EffectiveCtx` + `EnvOK` + `KnownOK` automatically whenever
`context_reset = true` and `ViewsMapsTotal inp` holds. -/
theorem exists_effectiveCtx_of_mapsTotal {inp : parse.Input} {ctx₀ : synthetic.Context}
    {rows : U32 → Option env.Decl}
    (hReset : inp.context_reset = true)
    (hnt : NameTablesOK inp.env)
    (hE : EnvOK inp.t inp.env ctx₀ rows)
    (hTot : ViewsMapsTotal inp) :
    ∃ ctx, EffectiveCtx inp ctx ∧ EnvOK inp.t inp.env ctx rows ∧ KnownOK inp.env ctx ctx.known :=
  exists_effectiveCtx_of_spelling_total hReset hnt hE fun _ text _ =>
    spelling_total_of_mapsTotal hE hTot text

/-- Per-job well-formedness invariant shared by queued jobs (`inp.jobs`) and in-flight batch jobs
(`inp.pending_batch`). -/
def JobRowOK (inp : parse.Input) (rows : U32 → Option env.Decl) (job : parse.Job) : Prop :=
  job.decl.unsafe_ = false ∧ job.decl.«partial» = false ∧
  rows job.decl.name = some job.decl ∧
  job.context.live = false ∧
  job.context.generation.val ≤ inp.generations.val ∧
  (job.context.generation = inp.context.generation → job.context = inp.context) ∧
  KnownOK inp.env job.context job.context.known ∧
  EnvOK inp.t inp.env job.context rows

/-- In-flight batch invariant (`inp.pending_batch`): when `none`, `inp.pending` is empty; when
`some batch`, every job in `batch.jobs` satisfies `JobRowOK` with generation-unique contexts. -/
def PendingBatchOK (inp : parse.Input) (rows : U32 → Option env.Decl) : Prop :=
  match inp.pending_batch with
  | none => inp.pending.val = []
  | some batch =>
    (∀ job ∈ batch.jobs.val, JobRowOK inp rows job) ∧
    (∀ j1 ∈ batch.jobs.val, ∀ j2 ∈ batch.jobs.val,
      j1.context.generation = j2.context.generation → j1.context = j2.context)

/-- **M4 View-Parameterized Input-to-Metalean Coupling (`ideas/m4-entry-points-and-footprint.md` §2.1):**
generalizes `M1InputCoupled` with:
- explicit root-input tracking (`inp.root = T.isRoot`),
- `EffectiveCtx inp ctx` (uniquely determining `staticWorld` both when `context_reset = false` and
  when `context_reset = true` after masks, ownership updates, and rollbacks),
- `PartialMaskCoherent` (with requested `(modIdx, display)` owner) and Rust-faithful
  `ViewRoutingCoherent`,
- structural `FingerprintsValidFor inp inp.fingerprints`,
- support for in-flight batches (`PendingBatchOK inp rows`), and
- clean split between unpoisoned (`inp.transaction_failed = false`, where every installed safe row
  either resolves in `T.base.B`, is queued in `inp.jobs`, or is in-flight in `inp.pending_batch`)
  and poisoned (`inp.transaction_failed = true`, where every settled row of the retained prefix
  `rows_clean ⊑ rows` resolves in `T.base.B` while post-failure debris awaits `rollback`). -/
def M4InputCoupled (inp : parse.Input) (T : M4Target) : Prop :=
  ∃ (rows : U32 → Option env.Decl) (ctx : synthetic.Context),
    inp.root = T.isRoot ∧
    StoreOK inp.t.u.levels inp.t.scope ∧
    LevelArenaWF inp.t.u.levels ∧
    InstOK inp.t ∧
    NameTablesOK inp.env ∧
    EffectiveCtx inp ctx ∧
    inp.context.live = false ∧
    inp.context.generation.val ≤ inp.generations.val ∧
    EnvOK inp.t inp.env ctx rows ∧
    KnownOK inp.env ctx ctx.known ∧
    PartialMaskCoherent inp rows ∧
    ViewRoutingCoherent inp rows ∧
    FingerprintsValidFor inp inp.fingerprints ∧
    PendingBatchOK inp rows ∧
    (inp.transaction_failed = false → ∀ s ∈ inp.stores.val, StorePoolEntryOK inp rows s) ∧
    (∀ W' ev', StoreInv W' Ghost.init inp.checks ev') ∧
    (∀ job ∈ inp.jobs.val, JobRowOK inp rows job) ∧
    (∀ j1 ∈ inp.jobs.val, ∀ j2 ∈ inp.jobs.val,
      j1.context.generation = j2.context.generation → j1.context = j2.context) ∧
    (if inp.transaction_failed = false then
      ∀ n d, rows n = some d → d.unsafe_ = false → d.«partial» = false →
        (∃ occ, T.base.B.resolve n = some occ) ∨
        (∃ job ∈ inp.jobs.val, job.decl.name = n) ∨
        (∃ batch, inp.pending_batch = some batch ∧ ∃ job ∈ batch.jobs.val, job.decl.name = n)
    else
      ∃ rows_clean : U32 → Option env.Decl,
        (∀ n d, rows_clean n = some d → rows n = some d) ∧
        (∀ n d, rows_clean n = some d → d.unsafe_ = false → d.«partial» = false →
          ∃ occ, T.base.B.resolve n = some occ) ∧
        (∀ n occ, T.base.B.resolve n = some occ →
          ∃ d, rows_clean n = some d ∧ d.unsafe_ = false ∧ d.«partial» = false))

/-- Restricting `M4InputCoupled` to no active view, unpoisoned state, idle `pending_batch = none`,
and non-reset context yields `M1InputCoupled`. -/
theorem M4InputCoupled.toM1 {inp : parse.Input} {T : M4Target}
    (hC : M4InputCoupled inp T)
    (hNoMod : inp.views.current = none)
    (hNotFail : inp.transaction_failed = false)
    (hNoReset : inp.context_reset = false)
    (hNoPb : inp.pending_batch = none) :
    M1InputCoupled inp T.base := by
  obtain ⟨rows, ctx, _, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, _, hVrc, _,
    _, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
  have hctxEq : ctx = inp.context := hEff.2.2.1 hNoReset
  subst hctxEq
  simp only [hNotFail, ↓reduceIte] at hCov
  refine ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hNoMod, (hVrc.1 hNoMod).1,
    hNotFail, hNoPb, hStores hNotFail, hChkInv, hJobsInv, hJobsUniq, fun n d hr hu hp => ?_⟩
  rcases hCov n d hr hu hp with h1 | h2 | ⟨_, hpb, _⟩
  · exact .inl h1
  · exact .inr h2
  · rw [hNoPb] at hpb; cases hpb

/-- Lifting `M1InputCoupled` to `M4InputCoupled` when `pending = []`, `partial_definitions` is empty,
`views.local`/`views.minted` have `none` lookups and `minted` length 0, `fingerprints` is valid, and
`inp.context` is effective (`context_reset = false` or synced). -/
theorem M4InputCoupled.ofM1 {inp : parse.Input} {T₁ : M1Target}
    (hC : M1InputCoupled inp T₁)
    (hPend : inp.pending.val = [])
    (hNoPart : inp.views.partial_definitions.val = [])
    (hLocGet : ∀ d, mapGetU32 inp.views.«local» d = Result.ok none)
    (hTot : ViewsMapsTotal inp)
    (hNoMint : mapLenU32 inp.views.minted = Result.ok 0#usize)
    (hNoMintGet : ∀ c, mapGetU32 inp.views.minted c = Result.ok none)
    (hFp : FingerprintsValidFor inp inp.fingerprints)
    (hResetSync : inp.context_reset = true → ContextSynced inp) :
    M4InputCoupled inp (M4Target.ofM1 T₁ inp.root) := by
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hNoMod, hLoc0,
    hNotFail, hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
  refine ⟨rows, inp.context, rfl, hok, hlw, hinst, hnt,
    ⟨hlive, hgenLe, fun _ => rfl, hResetSync⟩, hlive, hgenLe, hE, hknOK,
    ⟨fun _ => hNoPart, by rw [hNoPart]; exact .nil, fun orig hmem => by rw [hNoPart] at hmem; cases hmem⟩,
    ⟨fun _ => ⟨hLoc0, hLocGet, hNoMint, hNoMintGet⟩, (fun _ hc => by rw [hNoMod] at hc; cases hc), hTot⟩,
    hFp, by unfold PendingBatchOK; rw [hNoPb]; exact hPend, fun _ => hStores, hChkInv, hJobsInv, hJobsUniq, ?_⟩
  simp only [hNotFail, ↓reduceIte]
  intro n d hr hu hp
  rcases hCov n d hr hu hp with h1 | h2
  · exact .inl h1
  · exact .inr (.inl h2)

/-- **Unpoisoned Settled Safe Declaration Coverage (`M4InputCoupled`):**
whenever `inp.transaction_failed = false`, `inp.jobs.val = []`, and `inp.pending_batch = none`,
every safe declaration stored in `inp.env` resolves in `T.base.B.resolve`. -/
theorem M4InputCoupled.settled_coverage {inp : parse.Input} {T : M4Target}
    (hC : M4InputCoupled inp T)
    (hNotFail : inp.transaction_failed = false)
    (hEmpty : inp.jobs.val = [])
    (hNoPb : inp.pending_batch = none)
    {n : U32} {d : env.Decl}
    (hGet : env.Environment.get inp.env n = Result.ok (.Ok d))
    (hUns : d.unsafe_ = false) (hPart : d.«partial» = false) :
    ∃ occ, T.base.B.resolve n = some occ := by
  obtain ⟨rows, _, _, _, _, _, _, _, _, _, hE, _, _, _, _, _, _, _, _, _, hCov⟩ := hC
  simp only [hNotFail, ↓reduceIte] at hCov
  have hrow : rows n = some d := (env_get_rows hE.table n d).mp hGet
  rcases hCov n d hrow hUns hPart with hRes | ⟨job, hmem, _⟩ | ⟨_, hpb, _⟩
  · exact hRes
  · rw [hEmpty] at hmem; cases hmem
  · rw [hNoPb] at hpb; cases hpb

/-- **Poisoned Retained-Prefix Coverage (`M4InputCoupled`):**
when `inp.transaction_failed = true` (e.g. after a failed `flush` leaving fresh ill-typed debris
installed until `rollback`), every settled safe occurrence in `T.base.B.resolve` is retained in
`inp.env` as a safe declaration in `rows_clean ⊑ rows`. -/
theorem M4InputCoupled.poisoned_retained_coverage {inp : parse.Input} {T : M4Target}
    (hC : M4InputCoupled inp T) (hFail : inp.transaction_failed = true)
    {n : U32} {occ : Occurrence} (hRes : T.base.B.resolve n = some occ) :
    ∃ d, env.Environment.get inp.env n = Result.ok (.Ok d) ∧
      d.unsafe_ = false ∧ d.«partial» = false := by
  obtain ⟨rows, _, _, _, _, _, _, _, _, _, hE, _, _, _, _, _, _, _, _, _, hCov⟩ := hC
  simp only [hFail, Bool.true_eq_false, ↓reduceIte] at hCov
  obtain ⟨rows_clean, hSub, _, hRet⟩ := hCov
  obtain ⟨d, hrc, hu, hp⟩ := hRet n occ hRes
  exact ⟨d, (env_get_rows hE.table n d).mpr (hSub n d hrc), hu, hp⟩

/-- `staticWorld.decl` reads `rows` directly from `EnvRows` (independent of `ctx`). -/
theorem staticWorld_decl_eq_rows_table {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (htab : EnvRows ev rows) (n : U32) :
    (staticWorld t ev ctx kn).decl n = (rows n).map declInfo := by
  dsimp only [staticWorld]
  split
  · rename_i hex
    obtain ⟨r, hget, h⟩ := bind_eq_ok hex.choose_spec
    cases r with
    | Ok v =>
      cases core.result.Result.Ok.inj (Result.ok_injective h)
      rw [(env_get_rows htab n _).mp hget]; rfl
    | Err _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
  · rename_i hneg
    cases hr : rows n with
    | none => rfl
    | some d =>
      exact (hneg ⟨d, by rw [(env_get_rows htab n d).mpr hr, bind_ok]⟩).elim

/-- **Constructive `BindingTableAtView` + `ProtectedSpellingsUnshadowed` Wiring:**
given a settled unpoisoned `M4InputCoupled inp T` and `WorldAgreesC` (with `T.base.g` agreeing with
`nameGet inp.env` on `fixedSpellings` and a fresh unused `occNone` outside `T.base.B.coord`),
constructs the exact `PhysicalBindingTable` `B_phys` satisfying `BindingTableAtView inp rows B_phys
(viewScopedBinding inp T.base.g T.base.B)`. -/
theorem bindingTableAtView_of_coupled {inp : parse.Input} {T : M4Target}
    {rows : U32 → Option env.Decl} {ctx : synthetic.Context} {hE₀ : EnvWF T.base.E}
    (htab : EnvRows inp.env rows)
    (_hCov : ∀ n d, rows n = some d → d.unsafe_ = false → d.«partial» = false →
      ∃ occ, T.base.B.resolve n = some occ)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env ctx ctx.known) T.base.g T.base.K
      (T.toLogicalWorld inp hE₀))
    (hGenName : ∀ sp ∈ fixedSpellings, ∀ n,
      nameGet inp.env (toStr sp.toString) = Result.ok (some n) → T.base.g.resolve sp = some n)
    (occNone : Occurrence) (hOccNone : T.base.B.coord occNone = none) :
    ∃ B_phys : PhysicalBindingTable T.base.ζ,
      BindingTableAtView inp rows B_phys (viewScopedBinding inp T.base.g T.base.B) := by
  classical
  let B_safe := viewScopedBinding inp T.base.g T.base.B
  have hSafeRes : ∀ n occ, T.base.B.resolve n = some occ →
      ∃ d rc, rows n = some d ∧ d.unsafe_ = false ∧ d.«partial» = false ∧ T.base.B.coord occ = some rc := by
    intro n occ hres
    obtain ⟨di, hdecl, hSafeDi⟩ := hWA.resolveSafe n occ hres
    rw [staticWorld_decl_eq_rows_table htab] at hdecl
    cases hr : rows n with
    | none => rw [hr] at hdecl; cases hdecl
    | some d =>
      rw [hr] at hdecl
      cases Option.some.inj hdecl
      obtain ⟨rc, _, _, _, hco, _⟩ := hWA.declSound n (declInfo d) occ (by rw [staticWorld_decl_eq_rows_table htab, hr]; rfl) hres
      exact ⟨d, rc, rfl, hSafeDi.1, hSafeDi.2, hco⟩
  let resolvePhys : U32 → Option Occurrence := fun n =>
    if (rows n).isSome ∧ ViewVisible inp n then
      match T.base.B.resolve n with
      | some occ => some occ
      | none => some occNone
    else none
  let supportPhys : Lean.Name → Option Occurrence := fun sp =>
    match B_safe.support sp with
    | some occ => some occ
    | none =>
      if h : sp ∈ fixedSpellings ∧
          ∃ n, nameGet inp.env (toStr sp.toString) = Result.ok (some n) ∧
            (rows n).isSome ∧ ViewVisible inp n ∧ parse.views.Input.visible_constant inp n = Result.ok n
      then some occNone else none
  refine ⟨⟨resolvePhys, T.base.B.coord, supportPhys⟩, ?_, ?_, ?_, (fun _ => rfl), ?_, ?_⟩
  · intro n
    dsimp only [resolvePhys]
    split
    · rename_i h; cases T.base.B.resolve n <;> simp [h]
    · rename_i h; simp [h]
  · intro n d occ hr hres hup
    dsimp only [resolvePhys] at hres
    split at hres
    · cases hbr : T.base.B.resolve n with
      | none => rw [hbr] at hres; cases Option.some.inj hres; exact hOccNone
      | some occ0 =>
        obtain ⟨d0, _, hr0, hu0, hp0, _⟩ := hSafeRes n occ0 hbr
        cases Option.some.inj (hr.symm.trans hr0)
        rcases hup with h | h <;> simp [h] at hu0 hp0
    · cases hres
  · intro n occ
    dsimp only [B_safe, viewScopedBinding, resolvePhys]
    constructor
    · intro h
      split at h
      · rename_i hvis
        obtain ⟨d, rc, hr, _, _, hco⟩ := hSafeRes n occ h
        have hcond : (rows n).isSome ∧ ViewVisible inp n := ⟨by simp [hr], hvis⟩
        rw [ite_eq_left hcond, h]
        exact ⟨rfl, rc, hco⟩
      · cases h
    · rintro ⟨hres, rc, hco⟩
      split at hres
      · rename_i hcond
        simp only [hcond.2, ↓reduceIte]
        cases hbr : T.base.B.resolve n with
        | none => rw [hbr] at hres; cases Option.some.inj hres; rw [hOccNone] at hco; cases hco
        | some occ0 => rw [hbr] at hres; exact hres
      · cases hres
  · intro sp occ
    dsimp only [supportPhys]
    constructor
    · intro h
      rw [h]
      dsimp only [B_safe, viewScopedBinding] at h
      cases hg : T.base.g.resolve sp with
      | none => rw [hg] at h; cases h
      | some n =>
        rw [hg] at h
        cases hs : T.base.B.support sp with
        | none => rw [hs] at h; cases h
        | some occ0 =>
          rw [hs] at h
          dsimp only at h
          split at h
          · rename_i hcond
            cases Option.some.inj h
            obtain ⟨_, rc, _, _, _, hco⟩ := hSafeRes n occ hcond.1
            exact ⟨rfl, rc, hco⟩
          · cases h
    · rintro ⟨hsp, rc, hco⟩
      cases hb : B_safe.support sp with
      | some occ0 => rw [hb] at hsp; exact hsp
      | none =>
        rw [hb] at hsp
        by_cases hcond : sp ∈ fixedSpellings ∧
            ∃ n, nameGet inp.env (toStr sp.toString) = Result.ok (some n) ∧
              (rows n).isSome ∧ ViewVisible inp n ∧ parse.views.Input.visible_constant inp n = Result.ok n
        · rw [dite_eq_left hcond] at hsp; cases Option.some.inj hsp; rw [hOccNone] at hco; cases hco
        · rw [dite_eq_right hcond] at hsp; cases hsp
  · intro sp n hsp hng
    constructor
    · rintro ⟨occ, hsup, hres⟩
      dsimp only [resolvePhys] at hres
      split at hres
      · rename_i hcond
        dsimp only [supportPhys] at hsup
        cases hb : B_safe.support sp with
        | some occ0 =>
          rw [hb] at hsup
          cases Option.some.inj hsup
          dsimp only [B_safe, viewScopedBinding] at hb
          rw [hGenName sp hsp n hng] at hb
          cases hts : T.base.B.support sp with
          | none => rw [hts] at hb; cases hb
          | some occ1 =>
            rw [hts] at hb; dsimp only at hb
            split at hb
            · rename_i hc; exact ⟨hcond.1, hcond.2, hc.2.2⟩
            · cases hb
        | none =>
          rw [hb] at hsup
          by_cases hcond2 : sp ∈ fixedSpellings ∧
              ∃ n', nameGet inp.env (toStr sp.toString) = Result.ok (some n') ∧
                (rows n').isSome ∧ ViewVisible inp n' ∧ parse.views.Input.visible_constant inp n' = Result.ok n'
          · obtain ⟨_, n', hng', hr', hv', hvc'⟩ := hcond2
            have hneq : n' = n := Option.some.inj (Result.ok_injective (hng'.symm.trans hng))
            subst hneq; exact ⟨hr', hv', hvc'⟩
          · rw [dite_eq_right hcond2] at hsup; cases hsup
      · cases hres
    · rintro ⟨hr, hvis, hvc⟩
      cases hbr : T.base.B.resolve n with
      | some occ =>
        have hSuppEq : T.base.B.support sp = some occ := by
          obtain ⟨d, _, hrd, hu, hp, _⟩ := hSafeRes n occ hbr
          have hsupp0 := hWA.spellingsAgree sp hsp
          rw [hGenName sp hsp n hng] at hsupp0
          dsimp only at hsupp0
          rw [staticWorld_decl_eq_rows_table htab, hrd] at hsupp0
          simp only [Option.map_some, declInfo, hu, hp, and_self, ↓reduceIte] at hsupp0
          obtain ⟨occ', hbr', hsup'⟩ := hsupp0
          have : occ' = occ := Option.some.inj (hbr'.symm.trans hbr)
          subst this; exact hsup'
        have hBs : B_safe.support sp = some occ := by
          dsimp only [B_safe, viewScopedBinding]
          rw [hGenName sp hsp n hng, hSuppEq]
          simp only [hbr, hvis, hvc, and_self, ↓reduceIte]
        refine ⟨occ, by dsimp only [supportPhys]; rw [hBs], ?_⟩
        dsimp only [resolvePhys]; simp only [hr, hvis, and_self, ↓reduceIte, hbr]
      | none =>
        have hBs : B_safe.support sp = none := by
          dsimp only [B_safe, viewScopedBinding]
          rw [hGenName sp hsp n hng]
          cases hts : T.base.B.support sp with
          | none => rfl
          | some occ0 => dsimp only; simp [hbr]
        refine ⟨occNone, ?_, ?_⟩
        · dsimp only [supportPhys]; rw [hBs]
          have hcond : sp ∈ fixedSpellings ∧
              ∃ n0, nameGet inp.env (toStr sp.toString) = Result.ok (some n0) ∧
                (rows n0).isSome ∧ ViewVisible inp n0 ∧ parse.views.Input.visible_constant inp n0 = Result.ok n0 :=
            ⟨hsp, n, hng, hr, hvis, hvc⟩
          rw [dite_eq_left hcond]
        · dsimp only [resolvePhys]; simp only [hr, hvis, and_self, ↓reduceIte, hbr]

/-- **Poisoned-State Witness (`kernel/src/parse/transaction.rs:140`):**
extending an unpoisoned settled input's `rows` with post-failure rows (such as an ill-typed
fresh declaration left installed after a failed `flush`) and setting `transaction_failed = true`
satisfies the poisoned branch of `M4InputCoupled` with `rows_clean` equal to the pre-failure rows. -/
theorem M4InputCoupled.poisoned_of_clean_extend {inp' : parse.Input} {T : M4Target}
    {rows_clean rows' : U32 → Option env.Decl} {ctx' : synthetic.Context}
    (hFail : inp'.transaction_failed = true)
    (hSub : ∀ n d, rows_clean n = some d → rows' n = some d)
    (hCleanCov : ∀ n d, rows_clean n = some d → d.unsafe_ = false → d.«partial» = false →
      ∃ occ, T.base.B.resolve n = some occ)
    (hCleanRet : ∀ n occ, T.base.B.resolve n = some occ →
      ∃ d, rows_clean n = some d ∧ d.unsafe_ = false ∧ d.«partial» = false)
    (hroot : inp'.root = T.isRoot)
    (hok : StoreOK inp'.t.u.levels inp'.t.scope)
    (hlw : LevelArenaWF inp'.t.u.levels)
    (hinst : InstOK inp'.t)
    (hnt : NameTablesOK inp'.env)
    (hEff : EffectiveCtx inp' ctx')
    (hlive : inp'.context.live = false)
    (hgenLe : inp'.context.generation.val ≤ inp'.generations.val)
    (hE : EnvOK inp'.t inp'.env ctx' rows')
    (hkn : KnownOK inp'.env ctx' ctx'.known)
    (hPmc : PartialMaskCoherent inp' rows')
    (hVrc : ViewRoutingCoherent inp' rows')
    (hFp : FingerprintsValidFor inp' inp'.fingerprints)
    (hPb : PendingBatchOK inp' rows')
    (hChkInv : ∀ W' ev', StoreInv W' Ghost.init inp'.checks ev')
    (hJobsInv : ∀ job ∈ inp'.jobs.val, JobRowOK inp' rows' job)
    (hJobsUniq : ∀ j1 ∈ inp'.jobs.val, ∀ j2 ∈ inp'.jobs.val,
      j1.context.generation = j2.context.generation → j1.context = j2.context) :
    M4InputCoupled inp' T := by
  refine ⟨rows', ctx', hroot, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hkn,
    hPmc, hVrc, hFp, hPb, (fun h0 => by rw [hFail] at h0; cases h0), hChkInv, hJobsInv, hJobsUniq, ?_⟩
  simp only [hFail, Bool.true_eq_false, ↓reduceIte]
  exact ⟨rows_clean, hSub, hCleanCov, hCleanRet⟩

/-- `declaration_identity` depends only on `env.decls` and `views.{declaration_rows, owner, base, identities}`. -/
theorem declaration_identity_congr {a b : parse.Input} (n : U32)
    (hd : a.env.decls = b.env.decls)
    (hdr : a.views.declaration_rows = b.views.declaration_rows)
    (how : a.views.owner = b.views.owner)
    (hba : a.views.base = b.views.base)
    (hid : a.views.identities = b.views.identities) :
    parse.views.Input.declaration_identity a n = parse.views.Input.declaration_identity b n := by
  unfold parse.views.Input.declaration_identity env.Environment.impl.decls
  rw [hd, hdr, how, hba, hid]

/-- Convenience helper: a `parse.Input` change that preserves `t`, `env`, `context`, `generations`,
`root`, `transaction_failed`, `EffectiveCtx`, `views` fields governing masking and routing,
`pending`/`pending_batch`, and `FingerprintsValidFor` preserves `M4InputCoupled`. -/
theorem m4_coupled_reframe {inp inp' : parse.Input} {T : M4Target}
    (hC : M4InputCoupled inp T)
    (hroot : inp'.root = inp.root)
    (ht : inp'.t = inp.t) (hev : inp'.env = inp.env)
    (hctx : inp'.context = inp.context) (hgen : inp'.generations = inp.generations)
    (hEffStep : ∀ ctx, EffectiveCtx inp ctx → EffectiveCtx inp' ctx)
    (htf : inp'.transaction_failed = inp.transaction_failed)
    (hcur : inp'.views.current = inp.views.current)
    (hloc : inp'.views.«local» = inp.views.«local»)
    (hmint : inp'.views.minted = inp.views.minted)
    (hcop : inp'.views.copies = inp.views.copies)
    (hcopOf : inp'.views.copy_of = inp.views.copy_of)
    (hpdef : inp'.views.partial_definitions = inp.views.partial_definitions)
    (hvis : ∀ n, ViewVisible inp n → ViewVisible inp' n)
    (howMono : ∀ q owner, mapGetU32 inp.views.owner q = Result.ok (some owner) →
      mapGetU32 inp'.views.owner q = Result.ok (some owner))
    (hTotStep : ViewsMapsTotal inp → ViewsMapsTotal inp')
    (hpmOw : ∀ orig ∈ inp.views.partial_definitions.val, ∀ cur owner modIdx,
      inp.views.current = some cur →
      mapGetU32 inp.views.owner orig.name = Result.ok (some owner) →
      parse.views.ModuleViews.includes inp.views cur owner = Result.ok true →
      mapGetU32 inp.views.modules modIdx = Result.ok (some owner) →
      mapGetU32 inp'.views.owner orig.name = Result.ok (some owner) ∧
      parse.views.ModuleViews.includes inp'.views cur owner = Result.ok true ∧
      mapGetU32 inp'.views.modules modIdx = Result.ok (some owner))
    (hfp : FingerprintsValidFor inp inp.fingerprints → FingerprintsValidFor inp' inp'.fingerprints)
    (hpend : inp'.pending = inp.pending)
    (hpb : inp'.pending_batch = inp.pending_batch)
    (hst : inp'.stores = inp.stores) (hchk : inp'.checks = inp.checks)
    (hjb : inp'.jobs = inp.jobs) :
    M4InputCoupled inp' T := by
  obtain ⟨rows, ctx, hrt, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp0,
    hPb0, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
  have hJobMap : ∀ job, JobRowOK inp rows job → JobRowOK inp' rows job := fun job h => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
    exact ⟨a1, a2, a3, a4, by rw [hgen]; exact a5, by rw [hctx]; exact a6,
      by rw [hev]; exact a7, by rw [ht, hev]; exact a8⟩
  refine ⟨rows, ctx, hroot.trans hrt, ?_, ?_, ?_, ?_,
    hEffStep ctx hEff,
    by rw [hctx]; exact hlive, by rw [hctx, hgen]; exact hgenLe,
    by rw [ht, hev]; exact hE, by rw [hev]; exact hknOK, ?_, ?_, hfp hFp0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht]; exact hok
  · rw [ht]; exact hlw
  · rw [ht]; exact hinst
  · rw [hev]; exact hnt
  · refine ⟨fun h => by rw [hpdef]; exact hPmc.1 (hcur ▸ h),
      by rw [hpdef]; exact hPmc.2.1,
      fun orig hmem => by
        rw [hpdef] at hmem
        obtain ⟨hp, hrok, ⟨cur, owner, hcur0, how0, hne, hinc, modIdx, disp, hmod0, hdisp⟩, hmask⟩ := hPmc.2.2 orig hmem
        obtain ⟨how', hinc', hmod'⟩ := hpmOw orig hmem cur owner modIdx hcur0 how0 hinc hmod0
        refine ⟨hp, by rw [ht, hev]; exact hrok, ⟨cur, owner, hcur.trans hcur0, how', hne, hinc',
          modIdx, disp, hmod', ?_⟩, hmask⟩
        rcases hdisp with rfl | ⟨copies, hcp, hcm⟩
        · exact .inl rfl
        · exact .inr ⟨copies, by rw [hcop]; exact hcp, hcm⟩⟩
  · refine ⟨fun h => by rw [hloc, hmint]; exact hVrc.1 (hcur ▸ h), fun cur hcur' => ?_,
      hTotStep hVrc.2.2⟩
    have hcur0 : inp.views.current = some cur := hcur.symm.trans hcur'
    refine ⟨fun d c hl => ?_, fun c d hm => ?_⟩
    · rw [hloc] at hl
      rcases (hVrc.2.1 cur hcur0).1 d c hl with ⟨hcd, hv, copies, hcp, hmem⟩ | hm
      · exact .inl ⟨hcd, hvis c hv, copies, by rw [hcop]; exact hcp, hmem⟩
      · exact .inr (by rw [hmint]; exact hm)
    · rw [hmint] at hm
      obtain ⟨hl, hstM⟩ := (hVrc.2.1 cur hcur0).2 c d hm
      refine ⟨by rw [hloc]; exact hl, ?_⟩
      rcases hstM with hr | ⟨hne, how0, hco0, copies, hcp, hcm⟩
      · exact .inl hr
      · exact .inr ⟨hne, howMono c cur how0, by rw [hcopOf]; exact hco0, copies, by rw [hcop]; exact hcp, hcm⟩
  · unfold PendingBatchOK at hPb0 ⊢
    rw [hpb, hpend]
    cases hpb0 : inp.pending_batch with
    | none => simp only [hpb0] at hPb0; exact hPb0
    | some batch =>
      simp only [hpb0] at hPb0
      exact ⟨fun j hj => hJobMap j (hPb0.1 j hj), hPb0.2⟩
  · intro htf' s hs
    rw [hst] at hs
    rcases hStores (htf.symm.trans htf') s hs with hNone | ⟨ctx', G, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    · exact Or.inl hNone
    · refine Or.inr ⟨ctx', G, h1, h2, by rw [hgen]; exact h3,
        by rw [hctx]; exact h4, by rw [hjb]; exact h5,
        by rw [hev]; exact h6, by rw [ht, hev]; exact h7,
        by rw [ht, hev]; exact h8, h9⟩
  · rw [hchk]; exact hChkInv
  · intro job hj; rw [hjb] at hj; exact hJobMap job (hJobsInv job hj)
  · rw [hjb]; exact hJobsUniq
  · rw [htf]
    by_cases htf0 : inp.transaction_failed = false
    · simp only [htf0, ↓reduceIte] at hCov ⊢
      intro n d hr hu hp; rw [hjb, hpb]; exact hCov n d hr hu hp
    · simp only [htf0] at hCov ⊢
      exact hCov

/-- `WorldAgreesC` reframing when `t`, `env`, and `context` are unchanged. -/
theorem worldAgreesC_reframe_same {inp inp' : parse.Input} {T : M4Target} {hE : EnvWF T.base.E}
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp hE))
    (ht : inp'.t = inp.t) (hev : inp'.env = inp.env) (hctx : inp'.context = inp.context) :
    WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp' hE) := by
  simpa [M4Target.toLogicalWorld, M1Target.toLogicalWorld, ht, hev, hctx] using hWA

/-! ### 2. `parse.Input.new_root`, `into_root`, `is_root`, and Publication/Read Refusal -/

/-- `parse.Input.into_root` flips `root := true` and preserves every other field, `M4InputCoupled`
(updating `isRoot := true`), `WorldAgreesC`, and `EnvJournaled`. -/
theorem input_into_root_sound {inp inp' : parse.Input} {T : M4Target}
    (h : parse.Input.into_root inp = Result.ok inp') :
    inp' = { inp with root := true } ∧
    (M4InputCoupled inp T → M4InputCoupled inp' { T with isRoot := true }) ∧
    (∀ {hE : EnvWF T.base.E},
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        ({ T with isRoot := true }.toLogicalWorld inp' hE)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  unfold parse.Input.into_root at h
  cases Result.ok_injective h
  have hFpa : FingerprintsAgree inp { inp with root := true } :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
     fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl rfl]; exact hd⟩
  refine ⟨rfl, fun hC => ?_, fun hWA => hWA, fun _ hj => hj⟩
  obtain ⟨rows, ctx, _, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp0,
    hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
  exact ⟨rows, ctx, rfl, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc,
    hFp0.mono hFpa, hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩

/-- `parse.Input.is_root` returns `inp.root` without mutating `inp`. -/
theorem input_is_root_spec (inp : parse.Input) :
    parse.Input.is_root inp = Result.ok inp.root := rfl

/-- `parse.Input.new` produces empty `partial_definitions`, `root = false`, empty `views.minted`,
and valid default `fingerprints`, yielding `M4InputCoupled inp (M4Target.init K)`. -/
theorem input_new_m4_coupled
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} {kn : nbe.Known} {K : U32 → Prop}
    (hnew : parse.Input.new threads = Result.ok inp)
    (hkn : nbe.Known.new inp.env inp.context = Result.ok kn) :
    inp.root = false ∧
    inp.views.partial_definitions.val = [] ∧
    FingerprintsValidFor inp inp.fingerprints ∧
    M4InputCoupled inp (M4Target.init K) ∧
    WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known)
      (M4Target.init K).base.g (M4Target.init K).base.K
      ((M4Target.init K).toLogicalWorld inp Metalean.Checker.Value.punitEnv_wf) := by
  have hS := input_new_entry_sound (K := K) hnew hkn
  obtain ⟨hjobs, hpend, hpb, hstores, htf, _, hcur, hloc, hlive, hgen, hcgen,
    hok, hlw, hinst, hE, _, hknOK, hnt, hchk, hWA, hnd, hsl, _⟩ := hS
  have hMeta : inp.root = false ∧ inp.views.partial_definitions.val = [] ∧
      (∀ d, mapGetU32 inp.views.«local» d = Result.ok none) ∧
      ViewsMapsTotal inp ∧
      mapLenU32 inp.views.minted = Result.ok 0#usize ∧
      (∀ c, mapGetU32 inp.views.minted c = Result.ok none) ∧
      ContextSynced inp ∧
      FingerprintsValidFor inp inp.fingerprints := by
    have hnew0 := hnew
    unfold parse.Input.new at hnew0
    obtain ⟨t, _, hnew0⟩ := bind_eq_ok hnew0
    obtain ⟨e, he, hnew0⟩ := bind_eq_ok hnew0
    obtain ⟨im, _, hnew0⟩ := bind_eq_ok hnew0
    obtain ⟨im1, _, hnew0⟩ := bind_eq_ok hnew0
    obtain ⟨dg, _, hnew0⟩ := bind_eq_ok hnew0
    obtain ⟨s, _, hnew0⟩ := bind_eq_ok hnew0
    obtain ⟨c, hc, hnew0⟩ := bind_eq_ok hnew0
    simp only [lift, alloc.sync.Arc.new, bind_ok] at hnew0
    obtain ⟨hm, _, hnew0⟩ := bind_eq_ok hnew0
    obtain ⟨hm1, _, hnew0⟩ := bind_eq_ok hnew0
    obtain ⟨mv, hmv, hnew0⟩ := bind_eq_ok hnew0
    obtain ⟨f, hf, hnew0⟩ := bind_eq_ok hnew0
    have hInpEq := Result.ok_injective hnew0
    have hrtF : inp.root = false := by rw [← hInpEq]
    have hvwEq : inp.views = mv := by rw [← hInpEq]
    have hfpEq : inp.fingerprints = f := by rw [← hInpEq]
    have hctxEq : inp.context = c := by rw [← hInpEq]
    have hevEq : inp.env = e := by rw [← hInpEq]
    have hmvFields : mv.partial_definitions.val = [] ∧
        (∀ d, mapGetU32 mv.«local» d = Result.ok none) ∧
        mv.«local».flat = none ∧
        (∀ n, ∃ o, mapGetU32 mv.owner n = Result.ok o) ∧
        BaseLenWF mv.closures ∧
        mapLenU32 mv.minted = Result.ok 0#usize ∧
        (∀ c, mapGetU32 mv.minted c = Result.ok none) := by
      unfold parse.views.ModuleViews.Insts.CoreDefaultDefault.default at hmv
      obtain ⟨m, hmDef, hmv⟩ := bind_eq_ok hmv
      obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
      obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
      obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
      obtain ⟨bClo, hbClo, hmv⟩ := bind_eq_ok hmv
      iterate 9 obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
      obtain ⟨v2, hv2, hmv⟩ := bind_eq_ok hmv
      obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
      cases Result.ok_injective hmv
      unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv2
      cases Result.ok_injective hv2
      exact ⟨rfl, map_default_get_none hmDef, map_default_flat_none hmDef,
        fun n => ⟨none, map_default_get_none hmDef n⟩, BaseLenWF.default hbClo,
        map_default_len_zero hmDef, map_default_get_none hmDef⟩
    have hcFields : c.generation = 0#u64 ∧ c.names = Array.repeat 120#usize none := by
      unfold synthetic.Context.new at hc
      obtain ⟨_, _, hc⟩ := bind_eq_ok hc
      cases Result.ok_injective hc
      exact ⟨rfl, rfl⟩
    have hNameMapTot : ∀ text : Str, ∃ o, nameGet inp.env text = Result.ok o := by
      intro text
      have hFlatNm : inp.env.name_map.flat = none := by
        rw [hevEq]
        unfold env.Environment.new at he
        obtain ⟨e0, he0, he⟩ := bind_eq_ok he
        iterate 4 obtain ⟨_, _, he⟩ := bind_eq_ok he
        obtain ⟨⟨mNm0, back⟩, hmut, he⟩ := bind_eq_ok he
        obtain ⟨mNm1, hmNm1, he⟩ := bind_eq_ok he
        cases Result.ok_injective he
        unfold env.Environment.Insts.CoreDefaultDefault.default at he0
        iterate 2 obtain ⟨_, _, he0⟩ := bind_eq_ok he0
        obtain ⟨mNmDef, hmNmDef, he0⟩ := bind_eq_ok he0
        iterate 5 obtain ⟨_, _, he0⟩ := bind_eq_ok he0
        cases Result.ok_injective he0
        unfold alloc.sync.Arc.default at hmNmDef
        have hflDef : mNmDef.flat = none := map_default_flat_none hmNmDef
        unfold env.Environment.name_map_mut alloc.sync.Arc.make_mut at hmut
        obtain ⟨⟨_, _⟩, _, hmut⟩ := bind_eq_ok hmut
        simp only [bind_ok] at hmut
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmut)
        exact (map_insert_flat hmNm1).trans hflDef
      unfold nameGet storage.Map.get
      simp only [alloc.sync.Arc.deref]
      rw [hashmap_get _ (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (f := id) (fun _ => rfl) Str.Insts.CoreHashHash lawfulEq_str _ text, bind_ok]
      cases ((inp.env.name_map.«local».contents.entries.find? (fun p => decide (id p.1 = text))).map Prod.snd) with
      | none => exact ⟨none, by simp [hFlatNm, core.option.Option.is_none]⟩
      | some v => exact ⟨some v, rfl⟩
    have hSync : ContextSynced inp := by
      refine ⟨fun i text ht => ?_, by rw [hctxEq, hcFields.1, hcFields.2]; exact hc⟩
      have hlt : i < 120 := by
        have hlen : synthetic.SPELLINGS.val.length = 120 := synthetic.SPELLINGS.property
        cases hsp : synthetic.SPELLINGS.val[i]? with
        | none => rw [hsp] at ht; cases ht
        | some _ => have := (List.getElem?_eq_some_iff.mp hsp).1; omega
      refine ⟨none, by rw [hctxEq, hcFields.2, Array.repeat_val, List.getElem?_replicate]; simp [hlt], ?_⟩
      unfold parse.views.Input.spelling env.Environment.impl.name_map
      simp only [alloc.sync.Arc.deref, bind_ok]
      obtain ⟨oNm, hoNm⟩ := hNameMapTot text
      unfold nameGet at hoNm
      simp only [alloc.sync.Arc.deref] at hoNm
      rw [hoNm, bind_ok]
      cases oNm with
      | none => rfl
      | some val =>
        dsimp only
        have hvc : parse.views.Input.visible_constant inp val = Result.ok val :=
          visible_constant_eq_of_local_none (by rw [hvwEq]; exact hmvFields.2.1 val)
        rw [hvc, bind_ok]
        simp only [↓reduceIte, env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok]
        unfold storage.Map.contains_key
        have hm := hE.table.map val; unfold lookupDeclInMap at hm
        rw [hm, bind_ok]
        simp [bind_ok, core.option.Option.is_some, core.bool.Bool.then_some]
    exact ⟨hrtF, by rw [hvwEq]; exact hmvFields.1, by rw [hvwEq]; exact hmvFields.2.1,
      ⟨by rw [hvwEq]; exact hmvFields.2.2.1, hNameMapTot,
       by rw [hvwEq]; exact hmvFields.2.2.2.1,
       (fun _ hc => by rw [hcur] at hc; cases hc),
       by rw [hvwEq]; exact hmvFields.2.2.2.2.1⟩,
      by rw [hvwEq]; exact hmvFields.2.2.2.2.2.1,
      by rw [hvwEq]; exact hmvFields.2.2.2.2.2.2,
      hSync, by rw [hfpEq]; exact FingerprintsValidFor.empty hf⟩
  obtain ⟨hroot, hpd, hlocGet, hTot, hmint0, hmintGet, hSync, hfp⟩ := hMeta
  have hC : M4InputCoupled inp (M4Target.init K) := by
    refine ⟨fun _ => none, inp.context, hroot, hok, hlw, hinst, hnt,
      EffectiveCtx.of_synced hlive (by rw [hcgen, hgen]) hSync, hlive,
      (by rw [hcgen, hgen]), hE, hknOK,
      ⟨fun _ => hpd, by rw [hpd]; exact .nil, fun orig hm => by rw [hpd] at hm; cases hm⟩,
      ⟨fun _ => ⟨hloc, hlocGet, hmint0, hmintGet⟩, (fun _ hc => by rw [hcur] at hc; cases hc), hTot⟩,
      hfp, by unfold PendingBatchOK; rw [hpb]; exact hpend,
      (fun _ s hs => by rw [hstores] at hs; cases hs),
      hchk,
      (fun job hj => by rw [hjobs] at hj; cases hj),
      (fun j1 hj1 => by rw [hjobs] at hj1; cases hj1),
      ?_⟩
    simp only [htf, ↓reduceIte]
    intro n d hr; cases hr
  have hknEq : kn = inp.context.known := by
    have hknCtx : nbe.Known.new inp.env inp.context = Result.ok inp.context.known := by
      unfold nbe.Known.new synthetic.known
      simp only [hlive, Bool.false_eq_true, ↓reduceIte]
    exact Result.ok_injective (hkn.symm.trans hknCtx)
  refine ⟨hroot, hpd, hfp, hC, ?_⟩
  rw [← hknEq]
  have hL : (M4Target.init K).toLogicalWorld inp Metalean.Checker.Value.punitEnv_wf =
      initLogicalWorld inputNewSrcLevels := by
    unfold M4Target.toLogicalWorld M1Target.toLogicalWorld M4Target.init M1Target.init
      initLogicalWorld
    rw [← hnd, ← hsl]
    rfl
  rw [hL]
  exact hWA

/-- **Headline Theorem (`parse.Input.new_root` Entry-Point Soundness):**
`parse.Input.new_root threads = Result.ok inp` produces a drained root input (`inp.root = true`)
coupled to `M4Target.initRoot K` with `WorldAgreesC` and `ForallEnv (StepOK Entry.SetSupported)`. -/
theorem input_new_root_sound
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} {kn : nbe.Known} {K : U32 → Prop}
    (hnew : parse.Input.new_root threads = Result.ok inp)
    (hkn : nbe.Known.new inp.env inp.context = Result.ok kn) :
    inp.root = true ∧
    inp.jobs.val = [] ∧
    inp.pending.val = [] ∧
    inp.transaction = none ∧
    inp.transaction_failed = false ∧
    inp.views.current = none ∧
    M4InputCoupled inp (M4Target.initRoot K) ∧
    WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known)
      (M4Target.initRoot K).base.g (M4Target.initRoot K).base.K
      ((M4Target.initRoot K).toLogicalWorld inp Metalean.Checker.Value.punitEnv_wf) ∧
    Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported)
      (Env.Prefix.refl : (M4Target.initRoot K).base.E.as ⟶ (M4Target.initRoot K).base.E.as) := by
  unfold parse.Input.new_root at hnew
  obtain ⟨inp0, h0, hinto⟩ := bind_eq_ok hnew
  obtain ⟨heq, hCmap, hWAmap, _⟩ := input_into_root_sound (T := M4Target.init K) hinto
  have hkn0 : nbe.Known.new inp0.env inp0.context = Result.ok kn := by
    rw [heq] at hkn; exact hkn
  have hS0 := input_new_entry_sound (K := K) h0 hkn0
  have hM0 := input_new_m4_coupled (K := K) h0 hkn0
  refine ⟨by rw [heq], by rw [heq]; exact hS0.1, by rw [heq]; exact hS0.2.1,
    by rw [heq]; exact hS0.2.2.2.2.2.1, by rw [heq]; exact hS0.2.2.2.2.1,
    by rw [heq]; exact hS0.2.2.2.2.2.2.1,
    hCmap hM0.2.2.2.1, hWAmap hM0.2.2.2.2, .refl⟩

/-- Root inputs refuse publication (`ensure_publishes` never returns `.Ok`). -/
theorem ensure_publishes_root_err {inp : parse.Input} (hroot : inp.root = true)
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.ensure_publishes inp = Result.ok r) :
    ∃ e, r = .Err e := by
  unfold parse.Input.ensure_publishes at h
  rw [hroot] at h
  simp only [↓reduceIte] at h
  obtain ⟨e, _, h⟩ := bind_eq_ok h
  exact ⟨e, (Result.ok_injective h).symm⟩

/-- Non-root inputs pass `ensure_publishes` with `.Ok ()`. -/
theorem ensure_publishes_nonroot_ok {inp : parse.Input} (hroot : inp.root = false) :
    parse.Input.ensure_publishes inp = Result.ok (.Ok ()) := by
  unfold parse.Input.ensure_publishes
  simp [hroot]

/-- Root inputs refuse export reading (`ensure_reads` never returns `.Ok`). -/
theorem ensure_reads_root_err {inp : parse.Input} (hroot : inp.root = true)
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.ensure_reads inp = Result.ok r) :
    ∃ e, r = .Err e := by
  unfold parse.Input.ensure_reads at h
  rw [hroot] at h
  simp only [↓reduceIte] at h
  obtain ⟨e, _, h⟩ := bind_eq_ok h
  exact ⟨e, (Result.ok_injective h).symm⟩

/-- Non-root inputs pass `ensure_reads` with `.Ok ()`. -/
theorem ensure_reads_nonroot_ok {inp : parse.Input} (hroot : inp.root = false) :
    parse.Input.ensure_reads inp = Result.ok (.Ok ()) := by
  unfold parse.Input.ensure_reads
  simp [hroot]

/-! ### 3. Pure Physical & View Inspections -/

/-- `parse.Input.get_decl` is pure and reads the exact row in `rows`. -/
theorem get_decl_spec {inp : parse.Input} {rows : U32 → Option env.Decl}
    (hRows : EnvRows inp.env rows) (n : U32) (d : env.Decl) :
    parse.Input.get_decl inp n = Result.ok (.Ok d) ↔ rows n = some d :=
  env_get_rows hRows n d

/-- `parse.Input.name_key` is pure and equals `env.Environment.name_key inp.env n`. -/
theorem name_key_spec (inp : parse.Input) (n : U32) :
    parse.Input.name_key inp n = env.Environment.name_key inp.env n := rfl

private theorem arena_index_cell {α : Type} {a : verified_arena.Arena α} {i : U32} {v : α}
    (hwf : InMemoryArenaWF a)
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a (UScalar.cast .Usize i) = Result.ok v) :
    arenaCell a i.val = some v := by
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get at h
  have htry := arena_try_get_eq_append (UScalar.cast .Usize i) hwf
  unfold verified_arena.Arena.try_get at htry
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at htry h
  rw [htry, bind_ok] at h
  cases hcell : (a.base.values.val ++ a.tail.val)[(UScalar.cast .Usize i).val]? with
  | none =>
    rw [hcell] at h
    simp [core.option.Option.expect] at h
  | some x =>
    rw [hcell] at h
    cases Result.ok_injective h
    rw [arenaCell_eq_append hwf]
    have hi : (UScalar.cast .Usize i).val = i.val := by
      have hb := i.hBounds
      simp only [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by
        rcases System.Platform.numBits_eq with h32 | h64
        · simp_all
        · simp_all; omega)
    simpa [hi] using hcell

/-- `parse.Input.name_text` is pure and returns the exact cell in `inp.env.names`. -/
theorem name_text_spec {inp : parse.Input} {n : U32} {s : Str}
    (hwf : InMemoryArenaWF inp.env.names)
    (h : parse.Input.name_text inp n = Result.ok s) :
    arenaCell inp.env.names n.val = some s := by
  unfold parse.Input.name_text env.Environment.impl.names at h
  simp only [lift, bind_ok] at h
  obtain ⟨a1, hidx, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact arena_index_cell hwf hidx

/-- `parse.Input.name_count` is pure and returns `arenaLen inp.env.names`. -/
theorem name_count_spec {inp : parse.Input} {k : Usize}
    (h : parse.Input.name_count inp = Result.ok k) :
    k.val = arenaLen inp.env.names := by
  unfold parse.Input.name_count env.Environment.impl.names at h
  simp only [bind_ok] at h
  exact Leap.Refinement.Terms.arena_len_spec h

/-- `parse.Input.get_level` is pure and returns the exact cell in `inp.t.u.levels`. -/
theorem get_level_spec {inp : parse.Input} {l : U32} {u : level_ast.Univ}
    (hwf : InMemoryArenaWF inp.t.u.levels)
    (h : parse.Input.get_level inp l = Result.ok u) :
    arenaCell inp.t.u.levels l.val = some u := by
  unfold parse.Input.get_level at h
  simp only [lift, bind_ok] at h
  exact arena_index_cell hwf h

/-- `parse.Input.get_node` is pure and returns the exact cell in `inp.t.scope.nodes`. -/
theorem get_node_spec {inp : parse.Input} {e : U32} {nd : expr_ast.Node}
    (hwf : InMemoryArenaWF inp.t.scope.nodes)
    (h : parse.Input.get_node inp e = Result.ok nd) :
    arenaCell inp.t.scope.nodes e.val = some nd := by
  unfold parse.Input.get_node term.Terms.Insts.CoreOpsDerefDerefStorage.deref at h
  simp only [lift, bind_ok] at h
  exact arena_index_cell hwf h

/-- `parse.Input.term_counts` is pure and returns `(arenaLen nodes, arenaLen levels)`. -/
theorem term_counts_spec {inp : parse.Input} {nn nl : Usize}
    (h : parse.Input.term_counts inp = Result.ok (nn, nl)) :
    nn.val = arenaLen inp.t.scope.nodes ∧ nl.val = arenaLen inp.t.u.levels :=
  terms_checkpoint_spec h

/-- `parse.Input.impl.count` is pure and returns `inp.count`. -/
theorem count_spec (inp : parse.Input) :
    parse.Input.impl.count inp = Result.ok inp.count := rfl

/-- `parse.views.Input.view_generation` is pure and returns `inp.views.generation`. -/
theorem view_generation_spec (inp : parse.Input) :
    parse.views.Input.view_generation inp = Result.ok inp.views.generation := rfl

/-- When `views.local` is empty, `visible_constant` is the identity function. -/
theorem visible_constant_empty_local {inp : parse.Input} (n : U32)
    (hLoc0 : mapLenU32 inp.views.«local» = Result.ok 0#usize) :
    parse.views.Input.visible_constant inp n = Result.ok n := by
  unfold parse.views.Input.visible_constant
  simp [hLoc0]

/-- General specification of `parse.views.Input.visible_constant`: returns the routed copy in
`views.local[n]` when present, else `n`. -/
theorem visible_constant_spec {inp : parse.Input} {n c : U32}
    (h : parse.views.Input.visible_constant inp n = Result.ok c) :
    (mapLenU32 inp.views.«local» = Result.ok 0#usize ∧ c = n) ∨
    (mapGetU32 inp.views.«local» n = Result.ok (some c)) ∨
    (mapGetU32 inp.views.«local» n = Result.ok none ∧ c = n) := by
  unfold parse.views.Input.visible_constant at h
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  by_cases hz : len = 0#usize
  · subst hz
    simp only [↓reduceIte] at h
    exact .inl ⟨hlen, (Result.ok_injective h).symm⟩
  · simp only [hz, ↓reduceIte] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | some v =>
      unfold core.option.OptionShared0T.copied core.option.Option.unwrap_or at h
      simp only [bind_ok] at h
      cases Result.ok_injective h
      exact .inr (.inl ho)
    | none =>
      unfold core.option.OptionShared0T.copied core.option.Option.unwrap_or at h
      simp only [bind_ok] at h
      exact .inr (.inr ⟨ho, (Result.ok_injective h).symm⟩)

/-- `parse.views.Input.declared` is pure and returns `true` iff the view-routed key `c`
(`visible_constant inp n`) is installed in `rows` and visible in `inp.views`. -/
theorem declared_spec {inp : parse.Input} {rows : U32 → Option env.Decl}
    (hRows : EnvRows inp.env rows) {n : U32} {b : Bool}
    (h : parse.views.Input.declared inp n = Result.ok b) :
    ∃ c, parse.views.Input.visible_constant inp n = Result.ok c ∧
      (b = true ↔ (rows c).isSome ∧ ViewVisible inp c) := by
  unfold parse.views.Input.declared at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok] at h
  have hck : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      inp.env.decls c = Result.ok (rows c).isSome := by
    unfold storage.Map.contains_key
    have hm := hRows.map c
    unfold lookupDeclInMap at hm
    rw [hm, bind_ok]
    cases rows c <;> rfl
  rw [hck, bind_ok] at h
  refine ⟨c, hc, ?_⟩
  cases hsm : (rows c).isSome with
  | false =>
    rw [hsm] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    simp
  | true =>
    rw [hsm] at h
    simp only [↓reduceIte] at h
    unfold ViewVisible
    constructor
    · intro hb; subst hb; exact ⟨rfl, h⟩
    · intro ⟨_, hv⟩; exact Result.ok_injective (h.symm.trans hv)

/-- When `views.current = none`, `ModuleViews.visible` returns `true` for every name. -/
theorem moduleViews_visible_none {mv : parse.views.ModuleViews}
    (hcur : mv.current = none) (n : U32) :
    parse.views.ModuleViews.visible mv n = Result.ok true := by
  unfold parse.views.ModuleViews.visible
  rw [hcur]

/-! ### 4. Memory Release (`take_large_checking_release` & `release_checking_memory`) -/

/-- `parse.Input.take_large_checking_release` reads and clears only `large_checking_release`,
preserving `M4InputCoupled`, `M1InputCoupled`, `WorldAgreesC`, and `EnvJournaled`. -/
theorem take_large_checking_release_coupled {inp inp' : parse.Input} {b : Bool} {T : M4Target}
    (h : parse.Input.take_large_checking_release inp = Result.ok (b, inp')) :
    b = inp.large_checking_release ∧
    inp' = { inp with large_checking_release := false } ∧
    (M4InputCoupled inp T → M4InputCoupled inp' T) ∧
    (M1InputCoupled inp T.base → M1InputCoupled inp' T.base) ∧
    (∀ {hE : EnvWF T.base.E},
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  unfold parse.Input.take_large_checking_release core.mem.take Bool.Insts.CoreDefaultDefault at h
  simp only [core.default.DefaultBool.default, bind_ok] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hFpa : FingerprintsAgree inp { inp with large_checking_release := false } :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
     fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl rfl]; exact hd⟩
  refine ⟨rfl, rfl,
    fun hC => m4_coupled_reframe hC rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl rfl rfl rfl rfl rfl
      (fun _ hv => hv) (fun _ _ ho => ho) (fun ht => ht) (fun _ _ _ _ _ _ ho hi hm => ⟨ho, hi, hm⟩)
      (fun hf => hf.mono hFpa) rfl rfl rfl rfl rfl,
    fun hC1 => hC1,
    fun hWA => hWA,
    fun _ hj => hj⟩

/-! #### `parse.pages.trim_decoded_pages` on BOTH mapped and unpacked bases -/

/-- In-house storage law for `storage.packed.Pages.trim` (to be discharged when `storage::packed`
is un-opaqued in M4 Part II): trimming decoded page caches preserves every `Pages.get` lookup.
Unpacked (`flat = none`) inputs do NOT use this law (`trim_decoded_pages_unpacked`). -/
def PagesTrimLaw : Prop :=
  ∀ {T : Type} (p p' : storage.packed.Pages T) (budget : Usize),
    storage.packed.Pages.trim p budget = Result.ok p' →
    ∀ i : Usize, storage.packed.Pages.get p' i = storage.packed.Pages.get p i

/-- Two `storage.Base T` values are identical except possibly for trimmed packed page caches that
agree on every `Pages.get` lookup. -/
def BasePagesAgree {T : Type} (b b' : storage.Base T) : Prop :=
  b' = b ∨
  ∃ (fl fl' : storage.Flat T),
    b.flat = some fl ∧ b'.flat = some fl' ∧
    b' = { b with flat := some fl' } ∧
    fl' = { fl with pages := fl'.pages } ∧
    (∃ p p', fl.pages = some p ∧ fl'.pages = some p' ∧
      ∀ i : Usize, storage.packed.Pages.get p' i = storage.packed.Pages.get p i)

theorem BasePagesAgree.refl {T : Type} (b : storage.Base T) : BasePagesAgree b b := .inl rfl

theorem BasePagesAgree.trans {T : Type} {a b c : storage.Base T}
    (h1 : BasePagesAgree a b) (h2 : BasePagesAgree b c) : BasePagesAgree a c := by
  rcases h1 with rfl | ⟨fa, fb, hfa, hfb, hba, hfba, pa, pb, hpa, hpb, hget1⟩
  · exact h2
  · rcases h2 with rfl | ⟨fb', fc, hfb', hfc, hcb, hfcb, pb', pc, hpb', hpc, hget2⟩
    · exact .inr ⟨fa, fb, hfa, hfb, hba, hfba, pa, pb, hpa, hpb, hget1⟩
    · cases Option.some.inj (hfb.symm.trans hfb')
      cases Option.some.inj (hpb.symm.trans hpb')
      refine .inr ⟨fa, fc, hfa, hfc, by rw [hcb, hba], by rw [hfcb, hfba],
        pa, pc, hpa, hpc, fun i => (hget2 i).trans (hget1 i)⟩

/-- `BasePagesAgree` preserves `storage.Base.get` and `storage.Base.index` for every index `i`
(covering BOTH mapped and unpacked bases). -/
theorem BasePagesAgree.get_eq {T : Type} {b b' : storage.Base T}
    (h : BasePagesAgree b b') (i : Usize) :
    storage.Base.get b' i = storage.Base.get b i := by
  rcases h with rfl | ⟨fl, fl', hfl, hfl', hbb, hff, p, p', hp, hp', hget⟩
  · rfl
  · unfold storage.Base.get
    have hv : b'.values = b.values := by rw [hbb]
    rw [hv, hfl, hfl']
    simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext o
    cases o with
    | some _ => rfl
    | none =>
      unfold storage.Base.get_packed
      rw [hfl, hfl']
      simp only [core.option.Option.as_ref, bind_ok]
      have hsl : fl'.sealed_len = fl.sealed_len := by rw [hff]
      have htl : fl'.tail = fl.tail := by rw [hff]
      have hpl : fl'.prefix_len = fl.prefix_len := by rw [hff]
      have hch : fl'.chunks = fl.chunks := by rw [hff]
      rw [hsl, htl, hpl, hch]
      split
      · rfl
      · split
        · rw [hp, hp']
          simp only [hget i]
        · rfl

theorem BasePagesAgree.index_eq {T : Type} {b b' : storage.Base T}
    (h : BasePagesAgree b b') (i : Usize) :
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index b' i =
      storage.Base.Insts.CoreOpsIndexIndexUsizeT.index b i := by
  unfold storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
  rw [h.get_eq i]

/-- Two `storage.Map K V` values agree except possibly for trimmed packed page caches inside
`flat.entries`. -/
def MapPagesAgree {K V : Type} (m m' : storage.Map K V) : Prop :=
  m' = m ∨
  ∃ (fl fl' : storage.FlatMap K V),
    m.flat = some fl ∧ m'.flat = some fl' ∧
    m' = { m with flat := some fl' } ∧
    fl' = { fl with entries := fl'.entries } ∧
    BasePagesAgree fl.entries fl'.entries

theorem MapPagesAgree.refl {K V : Type} (m : storage.Map K V) : MapPagesAgree m m := .inl rfl

theorem MapPagesAgree.trans {K V : Type} {a b c : storage.Map K V}
    (h1 : MapPagesAgree a b) (h2 : MapPagesAgree b c) : MapPagesAgree a c := by
  rcases h1 with rfl | ⟨fa, fb, hfa, hfb, hba, hfba, he1⟩
  · exact h2
  · rcases h2 with rfl | ⟨fb', fc, hfb', hfc, hcb, hfcb, he2⟩
    · exact .inr ⟨fa, fb, hfa, hfb, hba, hfba, he1⟩
    · cases Option.some.inj (hfb.symm.trans hfb')
      exact .inr ⟨fa, fc, hfa, hfc, by rw [hcb, hba], by rw [hfcb, hfba], he1.trans he2⟩

private theorem map_get_base_loop_pages_agree {K V Q : Type}
    (hK : core.hash.Hash K) (eQ : core.cmp.Eq Q) (bKQ : core.borrow.Borrow K Q)
    {m m' : storage.Map K V} {fl fl' : storage.FlatMap K V}
    (hBase : BasePagesAgree fl.entries fl'.entries)
    (key : Q) (slots : Slice U64) (hash : U32) :
    ∀ (n : Nat) (s remaining : Usize), remaining.val = n →
      storage.Map.get_base_loop hK eQ bKQ m' key fl' slots hash s remaining =
      storage.Map.get_base_loop hK eQ bKQ m key fl slots hash s remaining := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s remaining hn
    rw [storage.Map.get_base_loop]
    conv_rhs => rw [storage.Map.get_base_loop]
    by_cases hpos : remaining > 0#usize
    · have hpos' : 0 < remaining.val := by simpa using hpos
      obtain ⟨r1, hr1, hr1v⟩ := Leap.Refinement.Models.usize_sub_one_ok remaining hpos'
      have IH : ∀ s', storage.Map.get_base_loop hK eQ bKQ m' key fl' slots hash s' r1 =
          storage.Map.get_base_loop hK eQ bKQ m key fl slots hash s' r1 :=
        fun s' => ih r1.val (by omega) s' r1 rfl
      simp only [hpos, ↓reduceIte, hr1, bind_ok]
      congr 1; funext entry
      by_cases he : entry = 0#u64
      · simp [he]
      · simp only [he, ↓reduceIte, Aeneas.Std.bind_assoc]
        congr 1; funext i
        congr 1; funext i1
        have hs2Eq :
            (if i1 = hash then do
                let i2 ← lift (UScalar.cast .U32 entry)
                let o ← lift (U32.checked_sub i2 1#u32)
                let id ← core.option.Option.expect o (toStr "invalid flat slot")
                let fm ← lift (alloc.sync.Arc.deref fl')
                let i3 ← lift (UScalar.cast .Usize id)
                let (k, v) ← storage.Base.Insts.CoreOpsIndexIndexUsizeT.index fm.entries i3
                let t ← bKQ.borrow k
                let b ← core.cmp.impls.PartialEqShared.eq eQ.partialEqInst t key
                if b then Result.ok (Sum.inr (some v)) else Result.ok (Sum.inl ())
              else Result.ok (Sum.inl ())) =
            (if i1 = hash then do
                let i2 ← lift (UScalar.cast .U32 entry)
                let o ← lift (U32.checked_sub i2 1#u32)
                let id ← core.option.Option.expect o (toStr "invalid flat slot")
                let fm ← lift (alloc.sync.Arc.deref fl)
                let i3 ← lift (UScalar.cast .Usize id)
                let (k, v) ← storage.Base.Insts.CoreOpsIndexIndexUsizeT.index fm.entries i3
                let t ← bKQ.borrow k
                let b ← core.cmp.impls.PartialEqShared.eq eQ.partialEqInst t key
                if b then Result.ok (Sum.inr (some v)) else Result.ok (Sum.inl ())
              else Result.ok (Sum.inl ())) := by
          by_cases h1 : i1 = hash
          · simp only [h1, ↓reduceIte, lift, alloc.sync.Arc.deref, bind_ok, hBase.index_eq]
          · simp only [h1, ↓reduceIte]
        rw [hs2Eq]
        congr 1; funext s2
        cases s2 with
        | inl _ =>
          simp only [Aeneas.Std.bind_assoc, lift, bind_ok]
          congr 1; funext x
          congr 1; funext x1
          exact IH _
        | inr _ => rfl
    · simp only [hpos, ↓reduceIte]

private theorem std_bind_congr {α β : Type} {x y : Result α} {f g : α → Result β}
    (hxy : x = y) (hfg : ∀ a, f a = g a) :
    Std.bind x f = Std.bind y g := by
  subst hxy; exact congrArg (Std.bind x) (funext hfg)

/-- `MapPagesAgree` preserves `storage.Map.get` for every key `q` (covering BOTH mapped and
unpacked maps). -/
theorem MapPagesAgree.get_eq {K V Q : Type}
    (hK : core.hash.Hash K) (eK : core.cmp.Eq K) (shK : storage.StableHash K)
    (hQ : core.hash.Hash Q) (eQ : core.cmp.Eq Q) (shQ : storage.StableHash Q)
    (bKQ : core.borrow.Borrow K Q)
    {m m' : storage.Map K V} (h : MapPagesAgree m m') (key : Q) {r : Option V}
    (hg : storage.Map.get hK eK shK hQ eQ shQ bKQ m key = Result.ok r) :
    storage.Map.get hK eK shK hQ eQ shQ bKQ m' key = Result.ok r := by
  suffices hEq :
      storage.Map.get hK eK shK hQ eQ shQ bKQ m' key =
        storage.Map.get hK eK shK hQ eQ shQ bKQ m key by
    rw [hEq]; exact hg
  rcases h with rfl | ⟨fl, fl', hfl, hfl', hmm, hff, hBase⟩
  · rfl
  · unfold storage.Map.get
    have hloc : m'.«local» = m.«local» := by rw [hmm]
    have hrem : m'.removed = m.removed := by rw [hmm]
    rw [hloc, hrem]
    apply std_bind_congr rfl; intro o
    cases o with
    | some _ => rfl
    | none =>
      rw [hfl, hfl']
      dsimp only [core.option.Option.is_none, Option.isNone]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply std_bind_congr rfl; intro b1
      cases b1 with
      | true => simp only [↓reduceIte]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold storage.Map.get_base
        rw [hfl, hfl']
        dsimp only [core.option.Option.as_ref]
        rw [bind_ok, bind_ok]
        dsimp only [lift, alloc.sync.Arc.deref]
        rw [bind_ok, bind_ok]
        have hlk : fl'.lookup = fl.lookup := by rw [hff]
        rw [hlk]
        apply std_bind_congr
        · cases fl.lookup with
          | Hash _ => rfl
          | MappedHash _ => rfl
          | Dense index => simp only [bind_ok, hBase.index_eq]
        · intro s
          cases s with
          | inr _ => rfl
          | inl slots =>
            dsimp only
            apply std_bind_congr rfl; intro hash
            apply std_bind_congr rfl; intro s1
            rw [map_get_base_loop_pages_agree hK eQ bKQ hBase key slots hash _ s1 (Slice.len slots) rfl]

/-- Two `verified_arena.Arena T` values agree except possibly for trimmed packed page caches in
their `base`. -/
def ArenaPagesAgree {T : Type} (a a' : verified_arena.Arena T) : Prop :=
  a' = { a with base := a'.base } ∧ BasePagesAgree a.base a'.base

theorem ArenaPagesAgree.trans {T : Type} {a b c : verified_arena.Arena T}
    (h1 : ArenaPagesAgree a b) (h2 : ArenaPagesAgree b c) : ArenaPagesAgree a c :=
  ⟨by rw [h2.1, h1.1], h1.2.trans h2.2⟩

theorem BasePagesAgree.get_with_tail_eq {T : Type} {b b' : storage.Base T}
    (h : BasePagesAgree b b') (i : Usize) (tail : Slice T) :
    storage.Base.get_with_tail b' i tail = storage.Base.get_with_tail b i tail := by
  rcases h with rfl | ⟨fl, fl', hfl, hfl', hbb, hff, p, p', hp, hp', hget⟩
  · rfl
  · unfold storage.Base.get_with_tail
    have hv : b'.values = b.values := by rw [hbb]
    have hl : b'.len = b.len := by rw [hbb]
    rw [hv, hl]
    dsimp only
    apply std_bind_congr rfl; intro o
    cases o with
    | some _ => rfl
    | none =>
      dsimp only
      apply std_bind_congr rfl; intro i1
      apply std_bind_congr rfl; intro o1
      cases o1 with
      | some _ => rfl
      | none =>
        unfold storage.Base.get_packed
        rw [hfl, hfl']
        simp only [core.option.Option.as_ref, bind_ok]
        have hsl : fl'.sealed_len = fl.sealed_len := by rw [hff]
        have htlf : fl'.tail = fl.tail := by rw [hff]
        have hpl : fl'.prefix_len = fl.prefix_len := by rw [hff]
        have hch : fl'.chunks = fl.chunks := by rw [hff]
        rw [hsl, htlf, hpl, hch]
        split
        · rfl
        · split
          · rw [hp, hp']; simp only [hget i]
          · rfl

theorem ArenaPagesAgree.try_get_eq {T : Type} {a a' : verified_arena.Arena T}
    (h : ArenaPagesAgree a a') (i : Usize) :
    verified_arena.Arena.try_get a' i = verified_arena.Arena.try_get a i := by
  unfold verified_arena.Arena.try_get
  simp only [lift, alloc.sync.Arc.deref, bind_ok]
  have htl : a'.tail = a.tail := by rw [h.1]
  rw [htl]
  exact h.2.get_with_tail_eq i _

theorem ArenaPagesAgree.index_eq {T : Type} {a a' : verified_arena.Arena T}
    (h : ArenaPagesAgree a a') (i : Usize) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a' i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i := by
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
  simp only [lift, alloc.sync.Arc.deref, bind_ok]
  have htl : a'.tail = a.tail := by rw [h.1]
  rw [htl, h.2.get_with_tail_eq i _]

private theorem arc_pages_mut_agree {C Record : Type}
    (inst : storage.PageCache C Record) (hArc : ArcGetMutLaw)
    {x : alloc.sync.Arc C} {o : Option (storage.packed.Pages Record)}
    {back : Option (storage.packed.Pages Record) → alloc.sync.Arc C}
    (h : alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut inst x = Result.ok (o, back)) :
    (o = none ∧ back none = x) ∨
    (∃ back0 : Option (storage.packed.Pages Record) → C,
      inst.pages_mut x = Result.ok (o, back0) ∧ ∀ o', back o' = back0 o') := by
  unfold alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut at h
  obtain ⟨⟨o0, gm⟩, hgm, h⟩ := bind_eq_ok h
  rcases hArc x o0 gm hgm with ⟨rfl, hback⟩ | ⟨rfl, hback⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl ⟨rfl, hback⟩
  · simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨o1, b1⟩, hpm, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inr ⟨b1, hpm, fun o' => hback (b1 o')⟩

private theorem base_pages_mut_agree {T : Type} (hTrim : PagesTrimLaw)
    {b : storage.Base T} {o : Option (storage.packed.Pages T)}
    {back : Option (storage.packed.Pages T) → storage.Base T}
    (h : storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut b = Result.ok (o, back)) :
    (o = none → back none = b) ∧
    (∀ p, o = some p → back (some p) = b ∧
      ∀ p' budget, storage.packed.Pages.trim p budget = Result.ok p' →
        BasePagesAgree b (back (some p'))) := by
  unfold storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut at h
  cases hf : b.flat with
  | none =>
    rw [hf] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ => rfl, fun _ hc => by cases hc⟩
  | some fl =>
    rw [hf] at h
    obtain ⟨⟨o1, ab⟩, ham, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    unfold core.option.Option.as_mut at ham
    cases hp : fl.pages with
    | none =>
      rw [hp] at ham
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ham)
      refine ⟨fun _ => ?_, fun _ hc => by cases hc⟩
      cases b; simp only at hf; subst hf; cases fl; simp only at hp; subst hp; rfl
    | some p0 =>
      rw [hp] at ham
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ham)
      refine ⟨(fun hc => by cases hc), fun p heq => ?_⟩
      cases Option.some.inj heq
      refine ⟨(by cases b; simp only at hf; subst hf; cases fl; simp only at hp; subst hp; rfl),
        fun p' budget htr => .inr ⟨fl, { fl with pages := some p' }, hf, rfl, rfl, rfl,
          p0, p', hp, rfl, hTrim p0 p' budget htr⟩⟩

private theorem map_pages_mut_agree {K V : Type} (hArc : ArcGetMutLaw) (hTrim : PagesTrimLaw)
    {m : storage.Map K V} {o : Option (storage.packed.Pages (K × V))}
    {back : Option (storage.packed.Pages (K × V)) → storage.Map K V}
    (h : storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut m = Result.ok (o, back)) :
    (o = none → back none = m) ∧
    (∀ p, o = some p → back (some p) = m ∧
      ∀ p' budget, storage.packed.Pages.trim p budget = Result.ok p' →
        MapPagesAgree m (back (some p'))) := by
  unfold storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut at h
  cases hf : m.flat with
  | none =>
    rw [hf] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ => rfl, fun _ hc => by cases hc⟩
  | some fl =>
    rw [hf] at h
    obtain ⟨⟨o0, gm⟩, hgm, h⟩ := bind_eq_ok h
    rcases hArc fl o0 gm hgm with ⟨rfl, hback⟩ | ⟨rfl, hback⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨fun _ => ?_, fun _ hc => by cases hc⟩
      rw [hback]; cases m; simp only at hf; subst hf; rfl
    · obtain ⟨⟨o1, pm⟩, hpm, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hNone, hSome⟩ := base_pages_mut_agree hTrim hpm
      refine ⟨fun hn => ?_, fun p hp => ?_⟩
      · subst hn; dsimp only; rw [hNone rfl, hback]; cases m; simp only at hf; subst hf; rfl
      · obtain ⟨hId, hTr⟩ := hSome p hp
        refine ⟨(by dsimp only; rw [hId, hback]; cases m; simp only at hf; subst hf; rfl),
          fun p' budget htr => ?_⟩
        dsimp only
        rw [hback]
        exact .inr ⟨fl, { fl with entries := pm (some p') }, hf, rfl, rfl, rfl, hTr p' budget htr⟩

private theorem visit_of_pages_mut_agree {C Record : Type}
    (inst : storage.PageCache C Record)
    {Rel : C → C → Prop} (hRefl : ∀ x, Rel x x)
    {b b' : parse.pages.Budget} {x x' : C}
    (hMut : ∀ o back, inst.pages_mut x = Result.ok (o, back) →
      (o = none → back none = x) ∧
      (∀ p, o = some p → back (some p) = x ∧
        ∀ p' budget, storage.packed.Pages.trim p budget = Result.ok p' →
          Rel x (back (some p'))))
    (h : parse.pages.Budget.visit inst b x = Result.ok (b', x')) :
    Rel x x' := by
  unfold parse.pages.Budget.visit at h
  obtain ⟨⟨o, pb⟩, hpm, h⟩ := bind_eq_ok h
  obtain ⟨hNone, hSome⟩ := hMut o pb hpm
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hsRel : (∀ c1, s = Sum.inl c1 → Rel x c1) ∧ (∀ b1 c1, s = Sum.inr (b1, c1) → Rel x c1) := by
    cases o with
    | none =>
      cases Result.ok_injective hs
      exact ⟨(fun _ he => by cases Sum.inl.inj he; rw [hNone rfl]; exact hRefl x),
        fun _ _ he => by cases he⟩
    | some p =>
      obtain ⟨hId, hTr⟩ := hSome p rfl
      obtain ⟨bsh, _, hs⟩ := bind_eq_ok hs
      cases bsh with
      | true =>
        cases Result.ok_injective hs
        exact ⟨(fun _ he => by cases Sum.inl.inj he; rw [hId]; exact hRefl x),
          fun _ _ he => by cases he⟩
      | false =>
        obtain ⟨bytes, _, hs⟩ := bind_eq_ok hs
        cases hk : b.keep with
        | none =>
          rw [hk] at hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          exact ⟨(fun _ he => by cases he), fun _ _ he => by
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inr.inj he); rw [hId]; exact hRefl x⟩
        | some keep =>
          rw [hk] at hs
          iterate 6 obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨p', htr, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          exact ⟨(fun _ he => by cases he), fun _ _ he => by
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inr.inj he); exact hTr p' _ htr⟩
  cases s with
  | inr p =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hsRel.2 p.1 p.2 rfl
  | inl c1 =>
    have hc1 := hsRel.1 c1 rfl
    dsimp only at h
    by_cases hkb : core.option.Option.is_none b.keep = true
    · simp only [hkb] at h
      obtain ⟨o1, _, h⟩ := bind_eq_ok h
      cases o1 with
      | none =>
        have h2 := (Prod.mk.inj (Result.ok_injective h)).2
        exact h2 ▸ hc1
      | some _ =>
        iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
        have h2 := (Prod.mk.inj (Result.ok_injective h)).2
        exact h2 ▸ hc1
    · simp only [hkb] at h
      have h2 := (Prod.mk.inj (Result.ok_injective h)).2
      exact h2 ▸ hc1

private theorem visit_arena_mapped {T : Type} (hArc : ArcGetMutLaw) (hTrim : PagesTrimLaw)
    {b b' : parse.pages.Budget} {a a' : verified_arena.Arena T}
    (h : parse.pages.Budget.visit (verified_arena.Arena.Insts.Leap_kernelStoragePageCache T) b a =
      Result.ok (b', a')) :
    ArenaPagesAgree a a' := by
  refine visit_of_pages_mut_agree _ (fun x => ⟨rfl, BasePagesAgree.refl _⟩) (fun o back hpm => ?_) h
  unfold verified_arena.Arena.Insts.Leap_kernelStoragePageCache at hpm
  dsimp only at hpm
  unfold verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut at hpm
  obtain ⟨⟨o0, b0⟩, hpm0, hpm⟩ := bind_eq_ok hpm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpm)
  rcases arc_pages_mut_agree _ hArc hpm0 with ⟨rfl, hback⟩ | ⟨b1, hpm1, hback⟩
  · refine ⟨fun _ => ?_, fun _ hc => by cases hc⟩
    simp only [hback]
  · obtain ⟨hN, hS⟩ := base_pages_mut_agree hTrim hpm1
    refine ⟨fun hn => ?_, fun p hp => ?_⟩
    · subst hn; simp only [hback, hN rfl]
    · obtain ⟨hId, hTr⟩ := hS p hp
      exact ⟨by simp only [hback, hId], fun p' budget htr => ⟨rfl, by simp only [hback]; exact hTr p' budget htr⟩⟩

private theorem visit_interner_mapped {K V : Type} (hArc : ArcGetMutLaw) (hTrim : PagesTrimLaw)
    {b b' : parse.pages.Budget} {m m' : verified_interner.Interner K V}
    (h : parse.pages.Budget.visit
      (verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair K V) b m =
      Result.ok (b', m')) :
    m' = { m with base := m'.base } ∧ MapPagesAgree m.base m'.base := by
  refine visit_of_pages_mut_agree
    (Rel := fun a b => b = { a with base := b.base } ∧ MapPagesAgree a.base b.base)
    _ (fun x => ⟨rfl, MapPagesAgree.refl _⟩) (fun o back hpm => ?_) h
  unfold verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair at hpm
  dsimp only at hpm
  unfold verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair.pages_mut at hpm
  obtain ⟨⟨o0, b0⟩, hpm0, hpm⟩ := bind_eq_ok hpm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpm)
  rcases arc_pages_mut_agree _ hArc hpm0 with ⟨rfl, hback⟩ | ⟨b1, hpm1, hback⟩
  · exact ⟨fun _ => by simp only [hback], fun _ hc => by cases hc⟩
  · obtain ⟨hN, hS⟩ := map_pages_mut_agree hArc hTrim hpm1
    refine ⟨fun hn => by subst hn; simp only [hback, hN rfl], fun p hp => ?_⟩
    obtain ⟨hId, hTr⟩ := hS p hp
    exact ⟨by simp only [hback, hId], fun p' budget htr => ⟨rfl, by simp only [hback]; exact hTr p' budget htr⟩⟩

private theorem visit_map_mapped {K V : Type} (hArc : ArcGetMutLaw) (hTrim : PagesTrimLaw)
    {b b' : parse.pages.Budget} {m m' : storage.Map K V}
    (h : parse.pages.Budget.visit (storage.Map.Insts.Leap_kernelStoragePageCachePair K V) b m =
      Result.ok (b', m')) :
    MapPagesAgree m m' :=
  visit_of_pages_mut_agree _ MapPagesAgree.refl (fun _ _ hpm => map_pages_mut_agree hArc hTrim hpm) h

private theorem visit_arc_map_mapped {K V : Type} (hArc : ArcGetMutLaw) (hTrim : PagesTrimLaw)
    {b b' : parse.pages.Budget} {m m' : alloc.sync.Arc (storage.Map K V)}
    (h : parse.pages.Budget.visit
      (alloc.sync.Arc.Insts.Leap_kernelStoragePageCache
        (storage.Map.Insts.Leap_kernelStoragePageCachePair K V)) b m =
      Result.ok (b', m')) :
    MapPagesAgree m m' := by
  refine visit_of_pages_mut_agree _ MapPagesAgree.refl (fun o back hpm => ?_) h
  unfold alloc.sync.Arc.Insts.Leap_kernelStoragePageCache at hpm
  dsimp only at hpm
  rcases arc_pages_mut_agree _ hArc hpm with ⟨rfl, hback⟩ | ⟨b1, hpm1, hback⟩
  · exact ⟨fun _ => hback, fun _ hc => by cases hc⟩
  · obtain ⟨hN, hS⟩ := map_pages_mut_agree hArc hTrim hpm1
    refine ⟨fun hn => by subst hn; rw [hback, hN rfl], fun p hp => ?_⟩
    obtain ⟨hId, hTr⟩ := hS p hp
    exact ⟨by rw [hback, hId], fun p' budget htr => by rw [hback]; exact hTr p' budget htr⟩

/-- Structural relation between `inp` and `inp'` across `trim_decoded_pages`: identical on every
field except trimmed packed page caches, which preserve every decoded cell and map lookup. -/
def InputPagesAgree (inp inp' : parse.Input) : Prop :=
  inp' = { inp with t := inp'.t, env := inp'.env } ∧
  inp'.t = { inp.t with scope := inp'.t.scope, u := inp'.t.u } ∧
  inp'.t.scope = { inp.t.scope with nodes := inp'.t.scope.nodes, «meta» := inp'.t.scope.«meta» } ∧
  inp'.t.u = { inp.t.u with levels := inp'.t.u.levels, map := inp'.t.u.map } ∧
  inp'.env = { inp.env with
    names := inp'.env.names, name_keys := inp'.env.name_keys,
    name_map := inp'.env.name_map, name_intern := inp'.env.name_intern,
    decls := inp'.env.decls } ∧
  ArenaPagesAgree inp.t.scope.nodes inp'.t.scope.nodes ∧
  ArenaPagesAgree inp.t.scope.«meta» inp'.t.scope.«meta» ∧
  ArenaPagesAgree inp.t.u.levels inp'.t.u.levels ∧
  (inp'.t.u.map = { inp.t.u.map with base := inp'.t.u.map.base } ∧ MapPagesAgree inp.t.u.map.base inp'.t.u.map.base) ∧
  ArenaPagesAgree inp.env.names inp'.env.names ∧
  ArenaPagesAgree inp.env.name_keys inp'.env.name_keys ∧
  MapPagesAgree inp.env.name_map inp'.env.name_map ∧
  MapPagesAgree inp.env.name_intern inp'.env.name_intern ∧
  MapPagesAgree inp.env.decls inp'.env.decls

theorem InputPagesAgree.trans {a b c : parse.Input}
    (h1 : InputPagesAgree a b) (h2 : InputPagesAgree b c) : InputPagesAgree a c :=
  ⟨by rw [h2.1, h1.1],
   by rw [h2.2.1, h1.2.1],
   by rw [h2.2.2.1, h1.2.2.1],
   by rw [h2.2.2.2.1, h1.2.2.2.1],
   by rw [h2.2.2.2.2.1, h1.2.2.2.2.1],
   h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1,
   ⟨by rw [h2.2.2.2.2.2.2.2.2.1.1, h1.2.2.2.2.2.2.2.2.1.1],
    h1.2.2.2.2.2.2.2.2.1.2.trans h2.2.2.2.2.2.2.2.2.1.2⟩,
   h1.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- `InputPagesAgree` preserves `FingerprintsAgree` (covering BOTH mapped and unpacked bases). -/
theorem InputPagesAgree.fingerprintsAgree {inp inp' : parse.Input} (h : InputPagesAgree inp inp') :
    FingerprintsAgree inp inp' := by
  obtain ⟨hinp, _, _, _, _, hN, _, hL, _, _, hK, _, _, hD⟩ := h
  refine ⟨fun e nd he => by rw [hN.try_get_eq]; exact he,
    fun l u hl => by rw [hL.index_eq]; exact hl,
    fun n k hk => by
      unfold env.Environment.name_key at hk ⊢
      simp only [lift, bind_ok] at hk ⊢
      rw [hK.index_eq]; exact hk,
    fun n d hd => ?_⟩
  unfold parse.views.Input.declaration_identity at hd ⊢
  have hv : inp'.views = inp.views := by rw [hinp]
  rw [hv]
  obtain ⟨o, ho, hd⟩ := bind_eq_ok hd
  rw [ho, bind_ok]
  cases o with
  | some _ => exact hd
  | none =>
    obtain ⟨o1, ho1, hd⟩ := bind_eq_ok hd
    rw [ho1, bind_ok]
    obtain ⟨s, hs, hd⟩ := bind_eq_ok hd
    rw [hs, bind_ok]
    cases s with
    | inr _ => exact hd
    | inl _ =>
      unfold env.Environment.impl.decls at hd ⊢
      simp only [alloc.sync.Arc.deref, bind_ok] at hd ⊢
      obtain ⟨b, hb, hd⟩ := bind_eq_ok hd
      have hb' : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
          inp'.env.decls n = Result.ok b := by
        unfold storage.Map.contains_key at hb ⊢
        obtain ⟨od, hod, hb⟩ := bind_eq_ok hb
        rw [hD.get_eq _ _ _ _ _ _ _ _ hod, bind_ok]
        exact hb
      rw [hb', bind_ok]
      exact hd

/-- `parse.pages.Budget.visit_input` preserves all decoded lookups on ANY mapped or unpacked input. -/
theorem visit_input_mapped (hArc : ArcGetMutLaw) (hTrim : PagesTrimLaw)
    {b b' : parse.pages.Budget} {inp inp' : parse.Input}
    (h : parse.pages.Budget.visit_input b inp = Result.ok (b', inp')) :
    InputPagesAgree inp inp' := by
  unfold parse.pages.Budget.visit_input at h
  obtain ⟨⟨b1, a⟩, ha, h⟩ := bind_eq_ok h
  obtain ⟨⟨b2, a1⟩, ha1, h⟩ := bind_eq_ok h
  obtain ⟨⟨b3, a2⟩, ha2, h⟩ := bind_eq_ok h
  obtain ⟨⟨b4, i⟩, hi, h⟩ := bind_eq_ok h
  obtain ⟨⟨e, b5⟩, he, h⟩ := bind_eq_ok h
  cases (Prod.mk.inj (Result.ok_injective h)).2
  unfold env.Environment.trim_pass at he
  obtain ⟨⟨c1, x1⟩, hx1, he⟩ := bind_eq_ok he
  obtain ⟨⟨c2, x2⟩, hx2, he⟩ := bind_eq_ok he
  obtain ⟨⟨c3, x3⟩, hx3, he⟩ := bind_eq_ok he
  obtain ⟨⟨c4, x4⟩, hx4, he⟩ := bind_eq_ok he
  obtain ⟨⟨c5, x5⟩, hx5, he⟩ := bind_eq_ok he
  cases (Prod.mk.inj (Result.ok_injective he)).1
  exact ⟨rfl, rfl, rfl, rfl, rfl,
    visit_arena_mapped hArc hTrim ha,
    visit_arena_mapped hArc hTrim ha1,
    visit_arena_mapped hArc hTrim ha2,
    visit_interner_mapped hArc hTrim hi,
    visit_arena_mapped hArc hTrim hx1,
    visit_arena_mapped hArc hTrim hx2,
    visit_arc_map_mapped hArc hTrim hx3,
    visit_map_mapped hArc hTrim hx4,
    visit_arc_map_mapped hArc hTrim hx5⟩

/-- **Mapped-Base Trimming Theorem (`parse.pages.trim_decoded_pages`):**
under `ArcGetMutLaw` and `PagesTrimLaw`, `trim_decoded_pages` on ANY mapped or unpacked input
preserves every decoded arena cell (`nodes`, `meta`, `levels`, `names`, `name_keys`), every map
lookup (`u.map`, `name_map`, `name_intern`, `decls`), `FingerprintsAgree`, and every non-storage
field of `inp`. -/
theorem trim_decoded_pages_mapped (hArc : ArcGetMutLaw) (hTrim : PagesTrimLaw)
    {inp inp' : parse.Input}
    (h : parse.pages.trim_decoded_pages inp = Result.ok inp') :
    InputPagesAgree inp inp' := by
  unfold parse.pages.trim_decoded_pages at h
  obtain ⟨lim, _, h1⟩ := bind_eq_ok h
  unfold parse.pages.trim at h1
  obtain ⟨b0, _, h2⟩ := bind_eq_ok h1
  obtain ⟨⟨b1, i1⟩, hv1, h3⟩ := bind_eq_ok h2
  have hi1 := visit_input_mapped hArc hTrim hv1
  simp only [Aeneas.Std.uncurry_apply_pair, lift, bind_ok] at h3
  split at h3
  · obtain ⟨⟨_, i2⟩, hv2, h4⟩ := bind_eq_ok h3
    cases Result.ok_injective h4
    exact hi1.trans (visit_input_mapped hArc hTrim hv2)
  · cases Result.ok_injective h3
    exact hi1

/-- Predicate stating that an input's trimmed arenas and maps have no packed flat backing
(`flat = none`), i.e., in-memory storage (where `trim_decoded_pages` is a literal no-op needing
zero `PagesTrimLaw`). -/
def InputUnpacked (inp : parse.Input) : Prop :=
  inp.t.scope.nodes.base.flat = none ∧
  inp.t.scope.meta.base.flat = none ∧
  inp.t.u.levels.base.flat = none ∧
  inp.t.u.map.base.flat = none ∧
  inp.env.names.base.flat = none ∧
  inp.env.name_keys.base.flat = none ∧
  inp.env.name_map.flat = none ∧
  inp.env.name_intern.flat = none ∧
  inp.env.decls.flat = none

private theorem base_pages_agree_unpacked {T : Type} {b b' : storage.Base T}
    (hf : b.flat = none) (h : BasePagesAgree b b') : b' = b := by
  rcases h with rfl | ⟨_, _, hfl, _, _, _, _⟩
  · rfl
  · rw [hf] at hfl; cases hfl

private theorem map_pages_agree_unpacked {K V : Type} {m m' : storage.Map K V}
    (hf : m.flat = none) (h : MapPagesAgree m m') : m' = m := by
  rcases h with rfl | ⟨_, _, hfl, _, _, _, _⟩
  · rfl
  · rw [hf] at hfl; cases hfl

private theorem arena_pages_agree_unpacked {T : Type} {a a' : verified_arena.Arena T}
    (hf : a.base.flat = none) (h : ArenaPagesAgree a a') : a' = a := by
  have hb := base_pages_agree_unpacked hf h.2
  rw [h.1, hb]

/-- `parse.pages.trim_decoded_pages` is the literal identity on any unpacked (`flat = none`) input
using ONLY `ArcGetMutLaw` (zero `PagesTrimLaw` needed). -/
theorem trim_decoded_pages_unpacked (hArc : ArcGetMutLaw)
    {inp inp' : parse.Input} (hu : InputUnpacked inp)
    (h : parse.pages.trim_decoded_pages inp = Result.ok inp') :
    inp' = inp := by
  -- Use `visit_input_mapped` with a vacuous `PagesTrimLaw`? No: on unpacked bases `Pages.trim` is
  -- never reached, so prove directly by `BasePagesAgree` on `flat = none` without `PagesTrimLaw`.
  have hVisit : ∀ {b b' : parse.pages.Budget} {i i' : parse.Input}, InputUnpacked i →
      parse.pages.Budget.visit_input b i = Result.ok (b', i') → i' = i := by
    intro b b' i i' hu0 hv
    have hNoneVisit : ∀ {C R : Type} (inst : storage.PageCache C R) {bb bb' : parse.pages.Budget}
        {x x' : C}, (∀ o pb, inst.pages_mut x = Result.ok (o, pb) → o = none ∧ pb none = x) →
        parse.pages.Budget.visit inst bb x = Result.ok (bb', x') → x' = x := by
      intro C R inst bb bb' x x' hN hv0
      exact visit_of_pages_mut_agree (Rel := fun a b => b = a) inst (fun _ => rfl)
        (fun o pb hpm => ⟨fun _ => (hN o pb hpm).2, fun _ hp => by rw [(hN o pb hpm).1] at hp; cases hp⟩) hv0
    have hArcNone : ∀ {C R : Type} (inst : storage.PageCache C R) {x : alloc.sync.Arc C}
        (hpm0 : inst.pages_mut x = Result.ok (none, fun _ => x)) o pb,
        alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut inst x = Result.ok (o, pb) →
        o = none ∧ pb none = x := fun {C R} inst {x} hpm0 o pb hpm => by
      rcases arc_pages_mut_agree inst hArc hpm with ⟨rfl, hb⟩ | ⟨b1, hpm1, hb⟩
      · exact ⟨rfl, hb⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hpm0.symm.trans hpm1))
        exact ⟨rfl, hb none⟩
    have hBaseN : ∀ {T : Type} {x : storage.Base T}, x.flat = none →
        storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut x = Result.ok (none, fun _ => x) :=
      fun {T} {x} hf => by unfold storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut; rw [hf]
    have hMapN : ∀ {K V : Type} {x : storage.Map K V}, x.flat = none →
        storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut x = Result.ok (none, fun _ => x) :=
      fun {K V} {x} hf => by unfold storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut; rw [hf]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hu0
    unfold parse.pages.Budget.visit_input at hv
    obtain ⟨⟨b1, a⟩, ha, hv⟩ := bind_eq_ok hv
    obtain ⟨⟨b2, a1⟩, ha1, hv⟩ := bind_eq_ok hv
    obtain ⟨⟨b3, a2⟩, ha2, hv⟩ := bind_eq_ok hv
    obtain ⟨⟨b4, it⟩, hit, hv⟩ := bind_eq_ok hv
    obtain ⟨⟨e, b5⟩, he, hv⟩ := bind_eq_ok hv
    have hAr : ∀ {T : Type} {bb bb' : parse.pages.Budget} {x x' : verified_arena.Arena T},
        x.base.flat = none →
        parse.pages.Budget.visit (verified_arena.Arena.Insts.Leap_kernelStoragePageCache T) bb x = Result.ok (bb', x') →
        x' = x := fun hf h0 => hNoneVisit _ (fun o pb hpm => by
          unfold verified_arena.Arena.Insts.Leap_kernelStoragePageCache at hpm; dsimp only at hpm
          unfold verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut at hpm
          obtain ⟨⟨o0, pb0⟩, hpm0, hpm⟩ := bind_eq_ok hpm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpm)
          obtain ⟨rfl, hb⟩ := hArcNone _ (hBaseN hf) o0 pb0 hpm0
          exact ⟨rfl, by simp [hb]⟩) h0
    have ea := hAr h1 ha
    have ea1 := hAr h2 ha1
    have ea2 := hAr h3 ha2
    have eit : it = i.t.u.map := hNoneVisit _ (fun o pb hpm => by
      unfold verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair at hpm; dsimp only at hpm
      unfold verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair.pages_mut at hpm
      obtain ⟨⟨o0, pb0⟩, hpm0, hpm⟩ := bind_eq_ok hpm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpm)
      obtain ⟨rfl, hb⟩ := hArcNone _ (hMapN h4) o0 pb0 hpm0
      exact ⟨rfl, by simp [hb]⟩) hit
    have ee : e = i.env := by
      unfold env.Environment.trim_pass at he
      obtain ⟨⟨_, x1⟩, hx1, he⟩ := bind_eq_ok he
      obtain ⟨⟨_, x2⟩, hx2, he⟩ := bind_eq_ok he
      obtain ⟨⟨_, x3⟩, hx3, he⟩ := bind_eq_ok he
      obtain ⟨⟨_, x4⟩, hx4, he⟩ := bind_eq_ok he
      obtain ⟨⟨_, x5⟩, hx5, he⟩ := bind_eq_ok he
      have ex1 := hAr h5 hx1
      have ex2 := hAr h6 hx2
      have ex3 : x3 = i.env.name_map := hNoneVisit _ (fun o pb hpm => hArcNone _ (hMapN h7) o pb hpm) hx3
      have ex4 : x4 = i.env.name_intern := hNoneVisit _ (fun o pb hpm => by
        unfold storage.Map.Insts.Leap_kernelStoragePageCachePair at hpm; dsimp only at hpm
        rw [hMapN h8] at hpm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpm); exact ⟨rfl, rfl⟩) hx4
      have ex5 : x5 = i.env.decls := hNoneVisit _ (fun o pb hpm => hArcNone _ (hMapN h9) o pb hpm) hx5
      cases (Prod.mk.inj (Result.ok_injective he)).1
      subst ex1 ex2 ex3 ex4 ex5; rfl
    cases (Prod.mk.inj (Result.ok_injective hv)).2
    subst ea ea1 ea2 eit ee; rfl
  unfold parse.pages.trim_decoded_pages at h
  obtain ⟨lim, _, h1⟩ := bind_eq_ok h
  unfold parse.pages.trim at h1
  obtain ⟨b0, _, h2⟩ := bind_eq_ok h1
  obtain ⟨⟨b1, i1⟩, hv1, h3⟩ := bind_eq_ok h2
  have hi1 := hVisit hu hv1
  subst hi1
  simp only [Aeneas.Std.uncurry_apply_pair, lift, bind_ok] at h3
  split at h3
  · obtain ⟨⟨_, i2⟩, hv2, h4⟩ := bind_eq_ok h3
    cases Result.ok_injective h4
    exact hVisit hu hv2
  · exact (Result.ok_injective h3).symm

/-- **Mapped-Base Headline Theorem (`parse.Input.release_checking_memory`):**
works for BOTH mapped (bootstrap/flat-backed) and unpacked inputs under `ArcGetMutLaw` and
`PagesTrimLaw`:
- On `.Err e` (poisoned or non-empty `jobs`/`pending`), `inp' = inp`.
- On `.Ok ()`, clears ONLY `inp.stores` (leaving `inp.checks` untouched), preserves every decoded
  arena cell (`nodes`, `meta`, `levels`, `names`, `name_keys`) and map lookup (`u.map`, `name_map`,
  `name_intern`, `decls`) via `InputPagesAgree`, and preserves `FingerprintsValidFor`.
(Because `InMemoryArenaWF` / `NameTablesOK` currently cover unpacked `flat = none` bases,
full `M4InputCoupled` / `WorldAgreesC` preservation is stated in `release_checking_memory_coupled`
below for unpacked bases; mapped-base `M4InputCoupled` awaits un-opaquing `storage::packed` in
M4 Part II.) -/
theorem release_checking_memory_coupled_mapped (hArc : ArcGetMutLaw) (hTrim : PagesTrimLaw)
    {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.release_checking_memory inp = Result.ok (r, inp')) :
    (∀ e, r = .Err e → inp' = inp) ∧
    (r = .Ok () →
      inp.transaction_failed = false ∧
      inp.jobs.val = [] ∧
      inp.pending.val = [] ∧
      inp'.stores.val = [] ∧
      inp'.checks = inp.checks ∧
      InputPagesAgree { inp with stores := alloc.vec.Vec.new nbe.Store } inp' ∧
      (FingerprintsValidFor inp inp.fingerprints → FingerprintsValidFor inp' inp'.fingerprints)) := by
  unfold parse.Input.release_checking_memory at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  cases rdy with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ _ => rfl, fun heq => by cases heq⟩
  | Ok _ =>
    have htf : inp.transaction_failed = false := by
      unfold parse.transaction.Input.transaction_ready at hrdy
      cases ht : inp.transaction_failed with
      | false => rfl
      | true =>
        rw [ht] at hrdy; simp only [↓reduceIte] at hrdy
        obtain ⟨_, _, hrdy⟩ := bind_eq_ok hrdy; cases Result.ok_injective hrdy
    obtain ⟨bj, hbj, h⟩ := bind_eq_ok h
    cases bj with
    | false =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨fun _ _ => rfl, fun heq => by cases heq⟩
    | true =>
      have hjEmpty : inp.jobs.val = [] := by
        unfold alloc.vec.Vec.is_empty at hbj; simpa using Result.ok_injective hbj
      obtain ⟨bp, hbp, h⟩ := bind_eq_ok h
      cases bp with
      | false =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨fun _ _ => rfl, fun heq => by cases heq⟩
      | true =>
        have hpEmpty : inp.pending.val = [] := by
          unfold alloc.vec.Vec.is_empty at hbp; simpa using Result.ok_injective hbp
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hpa := trim_decoded_pages_mapped hArc hTrim hs1
        have hFpa0 : FingerprintsAgree inp { inp with stores := alloc.vec.Vec.new nbe.Store } :=
          ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
           fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl rfl]; exact hd⟩
        refine ⟨(fun _ hc => by cases hc), fun _ =>
          ⟨htf, hjEmpty, hpEmpty, by rw [hpa.1]; rfl, by rw [hpa.1], hpa, fun hf => ?_⟩⟩
        have hfEq : s1.fingerprints = inp.fingerprints := by rw [hpa.1]
        rw [hfEq]
        exact hf.mono (hFpa0.trans hpa.fingerprintsAgree)

/-- **Unpacked-Base Headline Theorem (`parse.Input.release_checking_memory` Soundness):**
uses ONLY `ArcGetMutLaw` (zero `PagesTrimLaw`). On unpacked (`flat = none`) bases:
- On `.Err e` (poisoned input or non-empty `jobs`/`pending`), `inp' = inp`.
- On `.Ok ()`, clears ONLY `stores` (leaving `checks` untouched), preserving `M4InputCoupled`,
  `M1InputCoupled`, `WorldAgreesC`, and `EnvJournaled`. -/
theorem release_checking_memory_coupled (hArc : ArcGetMutLaw)
    {inp inp' : parse.Input} {T : M4Target}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hu : InputUnpacked inp)
    (h : parse.Input.release_checking_memory inp = Result.ok (r, inp')) :
    (∀ e, r = .Err e → inp' = inp) ∧
    (r = .Ok () →
      inp.transaction_failed = false ∧
      inp.jobs.val = [] ∧
      inp.pending.val = [] ∧
      inp' = { inp with stores := alloc.vec.Vec.new nbe.Store } ∧
      inp'.stores.val = [] ∧
      inp'.checks = inp.checks ∧
      (M4InputCoupled inp T → M4InputCoupled inp' T) ∧
      (M1InputCoupled inp T.base → M1InputCoupled inp' T.base) ∧
      (∀ {hE : EnvWF T.base.E},
        WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
          (T.toLogicalWorld inp hE) →
        WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
          (T.toLogicalWorld inp' hE)) ∧
      (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps)) := by
  unfold parse.Input.release_checking_memory at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  cases rdy with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ _ => rfl, fun heq => by cases heq⟩
  | Ok _ =>
    have htf : inp.transaction_failed = false := by
      unfold parse.transaction.Input.transaction_ready at hrdy
      cases ht : inp.transaction_failed with
      | false => rfl
      | true =>
        rw [ht] at hrdy; simp only [↓reduceIte] at hrdy
        obtain ⟨_, _, hrdy⟩ := bind_eq_ok hrdy; cases Result.ok_injective hrdy
    obtain ⟨bj, hbj, h⟩ := bind_eq_ok h
    cases bj with
    | false =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨fun _ _ => rfl, fun heq => by cases heq⟩
    | true =>
      have hjEmpty : inp.jobs.val = [] := by
        unfold alloc.vec.Vec.is_empty at hbj; simpa using Result.ok_injective hbj
      obtain ⟨bp, hbp, h⟩ := bind_eq_ok h
      cases bp with
      | false =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨fun _ _ => rfl, fun heq => by cases heq⟩
      | true =>
        have hpEmpty : inp.pending.val = [] := by
          unfold alloc.vec.Vec.is_empty at hbp; simpa using Result.ok_injective hbp
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have heq := trim_decoded_pages_unpacked (inp := { inp with stores := alloc.vec.Vec.new nbe.Store }) hArc hu hs1
        refine ⟨(fun _ he => by cases he), fun _ => ?_⟩
        subst heq
        have hFpa : FingerprintsAgree inp { inp with stores := alloc.vec.Vec.new nbe.Store } :=
          ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
           fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl rfl]; exact hd⟩
        refine ⟨htf, hjEmpty, hpEmpty, rfl, rfl, rfl, fun hC => ?_, fun hC1 => ?_,
          fun hWA => hWA, fun _ hj => hj⟩
        · obtain ⟨rows, ctx, hrt, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp0,
            hNoPb, _, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
          exact ⟨rows, ctx, hrt, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc,
            hFp0.mono hFpa, hNoPb, (fun _ s hs => by cases hs), hChkInv, hJobsInv, hJobsUniq, hCov⟩
        · obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hcur, hloc,
            htf0, hNoPb, _, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC1
          exact ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hcur, hloc,
            htf0, hNoPb, (fun s hs => by cases hs), hChkInv, hJobsInv, hJobsUniq, hCov⟩

/-! ### 5. Structural Fingerprint Soundness (`fingerprint_of` and `forget_fingerprints`) -/

private theorem fx_get_eq (m : std.collections.hash.map.HashMap U32 U128 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (k : U32) :
    std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket U32)
      U32.Insts.CoreHashHash core.cmp.EqU32 m k = Result.ok (fxGetU32 m k) := by
  simpa [fxGetU32] using
    hashmap_get rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher core.cmp.EqU32
      U32.Insts.CoreHashHash (f := id) (fun _ => rfl) U32.Insts.CoreHashHash lawfulEq_u32 m k

private theorem fx_index_some {m : std.collections.hash.map.HashMap U32 U128 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32} {v : U128}
    (h : std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
      core.cmp.EqU32 U32.Insts.CoreHashHash (core.borrow.Borrow.Blanket U32)
      core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k = Result.ok v) :
    fxGetU32 m k = some v := by
  unfold std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index at h
  rw [fx_get_eq, bind_ok] at h
  cases hfg : fxGetU32 m k with
  | none => rw [hfg] at h; simp at h
  | some w => rw [hfg] at h; cases Result.ok_injective h; rfl

private theorem fx_insert_get {m m' : std.collections.hash.map.HashMap U32 U128 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32} {v : U128} {old : Option U128}
    (h : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = Result.ok (old, m')) (q : U32) :
    fxGetU32 m' q = if q = k then some v else fxGetU32 m q := by
  have hc := hashmap_insert rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    core.cmp.EqU32 U32.Insts.CoreHashHash lawfulEq_u32 h
  unfold fxGetU32
  rw [hc]
  by_cases hqk : q = k
  · subst hqk
    simp [KernelModel.FiniteMap.put]
  · have hfilt : ∀ (pred f : U32 × U128 → Bool) (l : List (U32 × U128)),
        (∀ x, f x = true → pred x = true) →
        (l.filter pred).find? f = l.find? f := by
      intro pred f l hp
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        cases hph : pred hd with
        | true =>
          simp only [List.filter, hph, List.find?]
          cases f hd with
          | true => rfl
          | false => exact ih
        | false =>
          have hfh : f hd = false := by
            cases hf : f hd with
            | false => rfl
            | true => have := hp hd hf; rw [hph] at this; cases this
          simp only [List.filter, hph, List.find?, hfh]
          exact ih
    simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, List.find?,
      decide_eq_false (Ne.symm hqk), hqk, ↓reduceIte]
    exact congrArg (Option.map Prod.snd) (hfilt _ _ m.contents.entries (fun x hx => by
      simp only [decide_eq_true_eq] at hx ⊢
      exact fun hxk => hqk (hx.symm.trans hxk)))

private theorem fx_insert_preserves {P : U32 → U128 → Prop}
    {m m' : std.collections.hash.map.HashMap U32 U128 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32} {v : U128} {old : Option U128}
    (hm : ∀ q w, fxGetU32 m q = some w → P q w)
    (hv : P k v)
    (h : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = Result.ok (old, m')) :
    ∀ q w, fxGetU32 m' q = some w → P q w := by
  intro q w hq
  rw [fx_insert_get h q] at hq
  by_cases hqk : q = k
  · subst hqk; simp only [↓reduceIte, Option.some.injEq] at hq; subst hq; exact hv
  · simp only [hqk, ↓reduceIte] at hq; exact hm q w hq

private theorem fingerprints_constant_sound {inp : parse.Input} {f f' : declaration.identical.Fingerprints}
    {n : U32} {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    (hf : FingerprintsValidFor inp f)
    (h : declaration.identical.Fingerprints.constant f inp n = Result.ok (r, f')) :
    FingerprintsValidFor inp f' ∧ (∀ hval, r = .Ok hval → ConstantFp inp n hval) := by
  unfold declaration.identical.Fingerprints.constant at h
  rw [fx_get_eq, bind_ok] at h
  cases hget : fxGetU32 f.constants n with
  | some hv =>
    rw [hget] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hf, fun hval heq => by cases core.result.Result.Ok.inj heq; exact hf.1 n hv hget⟩
  | none =>
    rw [hget] at h
    obtain ⟨odi, hodi, h⟩ := bind_eq_ok h
    cases odi with
    | none =>
      iterate 8 obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hf, fun _ hc => by cases hc⟩
    | some di =>
      cases hmod : di.module with
      | Native module =>
        simp only [hmod] at h
        obtain ⟨i, hi, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        obtain ⟨h0, hh0, h⟩ := bind_eq_ok h
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨h1, hh1, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hcfp : ConstantFp inp n h1 :=
          ⟨di, hodi, by simp only [hmod, hi, hs, hh0, hi1, hh1, bind_ok]⟩
        exact ⟨⟨fx_insert_preserves hf.1 hcfp hins, hf.2.1, hf.2.2.1, hf.2.2.2⟩,
          fun hval heq => by cases core.result.Result.Ok.inj heq; exact hcfp⟩
      | Local slot =>
        simp only [hmod] at h
        obtain ⟨i, hi, h⟩ := bind_eq_ok h
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨h0, hh0, h⟩ := bind_eq_ok h
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        obtain ⟨h1, hh1, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hcfp : ConstantFp inp n h1 :=
          ⟨di, hodi, by simp only [hmod, hi, hi1, hh0, hi2, hh1, bind_ok]⟩
        exact ⟨⟨fx_insert_preserves hf.1 hcfp hins, hf.2.1, hf.2.2.1, hf.2.2.2⟩,
          fun hval heq => by cases core.result.Result.Ok.inj heq; exact hcfp⟩

private theorem fingerprints_name_loop_sound {inp : parse.Input} :
    ∀ todo f ev root f',
      ev = inp.env →
      FingerprintsValidFor inp f →
      declaration.identical.Fingerprints.name_loop todo f ev root = Result.ok f' →
      FingerprintsValidFor inp f' := by
  partial_induct declaration.identical.Fingerprints.name_loop
  intro loop ih todo f ev root f' hev hf h
  subst hev
  dsimp only at h
  obtain ⟨⟨o, todo1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact hf
  | some p =>
    rcases p with ⟨n, ready⟩
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsSpec :
        (∀ td, s = Sum.inl td → FingerprintsValidFor inp f) ∧
        (∀ f1 e1 r1 td1, s = Sum.inr (f1, e1, r1, td1) →
          e1 = inp.env ∧ FingerprintsValidFor inp f1) := by
      cases b with
      | true =>
        cases Result.ok_injective hs
        exact ⟨fun _ _ => hf, fun _ _ _ _ hc => by cases hc⟩
      | false =>
        obtain ⟨key, hkey, hs⟩ := bind_eq_ok hs
        obtain ⟨pre, hpre, hs⟩ := bind_eq_ok hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases s1 with
        | inr v =>
          cases Result.ok_injective hs
          exact ⟨fun _ _ => hf, fun _ _ _ _ hc => by cases hc⟩
        | inl _ =>
          obtain ⟨hv, hhv, hs⟩ := bind_eq_ok hs
          obtain ⟨⟨_, hm⟩, hins, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          have hnfp : NameFp inp.env n hv := by
            cases key with
            | Root => exact .root hkey hhv
            | Str p1 s2 =>
              obtain ⟨i, hi, hhv⟩ := bind_eq_ok hhv
              obtain ⟨i1, hi1, hhv⟩ := bind_eq_ok hhv
              obtain ⟨i2, hi2, hhv⟩ := bind_eq_ok hhv
              obtain ⟨s3, hs3, hhv⟩ := bind_eq_ok hhv
              obtain ⟨s4, hs4, hhv⟩ := bind_eq_ok hhv
              exact .str hkey (hf.2.1 p1 i1 (fx_index_some hi1))
                (by simp only [hi, hi2, hs3, hs4, hhv, bind_ok])
            | Num p1 k =>
              obtain ⟨i1, hi1, hhv⟩ := bind_eq_ok hhv
              obtain ⟨i2, hi2, hhv⟩ := bind_eq_ok hhv
              obtain ⟨i3, hi3, hhv⟩ := bind_eq_ok hhv
              exact .num hkey (hf.2.1 p1 i2 (fx_index_some hi2))
                (by simp only [hi1, hi3, hhv, bind_ok])
          exact ⟨(fun _ hc => by cases hc), fun _ _ _ _ he => by
            obtain ⟨rfl, hrest⟩ := Prod.mk.inj (Sum.inr.inj he)
            obtain ⟨rfl, _⟩ := Prod.mk.inj hrest
            exact ⟨rfl, ⟨hf.1, fx_insert_preserves hf.2.1 hnfp hins, hf.2.2.1, hf.2.2.2⟩⟩⟩
    cases s with
    | inl td => exact ih td f inp.env root f' rfl (hsSpec.1 td rfl) h
    | inr q =>
      rcases q with ⟨f1, e1, r1, td1⟩
      obtain ⟨he1, hf1⟩ := hsSpec.2 f1 e1 r1 td1 rfl
      exact ih td1 f1 e1 r1 f' he1 hf1 h

private theorem fingerprints_name_sound {inp : parse.Input} {f f' : declaration.identical.Fingerprints}
    {root : U32} {hv : U128}
    (hf : FingerprintsValidFor inp f)
    (h : declaration.identical.Fingerprints.name f inp.env root = Result.ok (hv, f')) :
    FingerprintsValidFor inp f' ∧ NameFp inp.env root hv := by
  unfold declaration.identical.Fingerprints.name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨f1, hf1, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hv1 := fingerprints_name_loop_sound _ f inp.env root f1 rfl hf hf1
  exact ⟨hv1, hv1.2.1 root i (fx_index_some hi)⟩

private theorem fingerprints_level_loop_sound {inp : parse.Input} :
    ∀ todo f f',
      FingerprintsValidFor inp f →
      declaration.identical.Fingerprints.level_loop todo f inp.t inp.env = Result.ok f' →
      FingerprintsValidFor inp f' := by
  partial_induct declaration.identical.Fingerprints.level_loop
  intro loop ih todo f f' hf h
  dsimp only at h
  obtain ⟨⟨o, todo1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact hf
  | some p =>
    rcases p with ⟨l, ready⟩
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b with
    | true => exact ih todo1 f f' hf h
    | false =>
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      cases Result.ok_injective hi
      obtain ⟨node, hnode, h⟩ := bind_eq_ok h
      obtain ⟨⟨a, b1⟩, _, h⟩ := bind_eq_ok h
      cases ready with
      | false =>
        obtain ⟨todo2, _, h⟩ := bind_eq_ok h
        obtain ⟨todo3, _, h⟩ := bind_eq_ok h
        cases b1 with
        | none => exact ih todo3 f f' hf h
        | some b2 =>
          obtain ⟨todo4, _, h⟩ := bind_eq_ok h
          exact ih todo4 f f' hf h
      | true =>
        obtain ⟨⟨f1, hv⟩, hcomp, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
        have hCompSpec : FingerprintsValidFor inp f1 ∧ LevelFp inp.t inp.env l hv := by
          cases node with
          | Zero =>
            obtain ⟨h1, hh1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcomp)
            exact ⟨hf, .zero hnode hh1⟩
          | Param p1 =>
            obtain ⟨i1, hi1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨⟨i2, f2⟩, hnm, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨h1, hh1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcomp)
            obtain ⟨hf2, hnfp⟩ := fingerprints_name_sound hf hnm
            exact ⟨hf2, .param hnode hnfp (by simp only [hi1, hh1, bind_ok])⟩
          | Succ a1 =>
            obtain ⟨i1, hi1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨i2, hi2, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨h1, hh1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcomp)
            exact ⟨hf, .succ hnode (hf.2.2.1 a1 i2 (fx_index_some hi2))
              (by simp only [hi1, hh1, bind_ok])⟩
          | Max a1 b2 =>
            obtain ⟨i1, hi1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨i2, hi2, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨i3, hi3, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨i4, hi4, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨h1, hh1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcomp)
            exact ⟨hf, .max hnode (hf.2.2.1 a1 i2 (fx_index_some hi2))
              (hf.2.2.1 b2 i4 (fx_index_some hi4)) (by simp only [hi1, hi3, hh1, bind_ok])⟩
          | IMax a1 b2 =>
            obtain ⟨i1, hi1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨i2, hi2, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨i3, hi3, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨i4, hi4, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨h1, hh1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcomp)
            exact ⟨hf, .imax hnode (hf.2.2.1 a1 i2 (fx_index_some hi2))
              (hf.2.2.1 b2 i4 (fx_index_some hi4)) (by simp only [hi1, hi3, hh1, bind_ok])⟩
        obtain ⟨hf1, hlfp⟩ := hCompSpec
        exact ih todo1 { f1 with levels := hm } f'
          ⟨hf1.1, hf1.2.1, fx_insert_preserves hf1.2.2.1 hlfp hins, hf1.2.2.2⟩ h

private theorem fingerprints_level_sound {inp : parse.Input} {f f' : declaration.identical.Fingerprints}
    {root : U32} {hv : U128}
    (hf : FingerprintsValidFor inp f)
    (h : declaration.identical.Fingerprints.level f inp.t inp.env root = Result.ok (hv, f')) :
    FingerprintsValidFor inp f' ∧ LevelFp inp.t inp.env root hv := by
  unfold declaration.identical.Fingerprints.level at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨f1, hf1, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hv1 := fingerprints_level_loop_sound _ f f1 hf hf1
  exact ⟨hv1, hv1.2.2.1 root i (fx_index_some hi)⟩

private theorem fingerprints_constant_expr_loop_sound {args : Slice U32} {inp : parse.Input} :
    ∀ f h0 idx f' h1,
      FingerprintsValidFor inp f →
      declaration.identical.Fingerprints.constant_expr_loop args f inp h0 idx = Result.ok (f', h1) →
      FingerprintsValidFor inp f' ∧ ConstArgsFp inp.t inp.env (args.val.drop idx.val) h0 h1 := by
  partial_induct declaration.identical.Fingerprints.constant_expr_loop
  intro loop ih f h0 idx f' h1 hf h
  dsimp only at h
  by_cases hlt : idx < Slice.len args
  · simp only [hlt, ↓reduceIte] at h
    have hltNat : idx.val < args.val.length := hlt
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    obtain ⟨⟨huFp, f1⟩, hlvl, h⟩ := bind_eq_ok h
    obtain ⟨hmid, hhmid, h⟩ := bind_eq_ok h
    obtain ⟨idx1, hidx1, h⟩ := bind_eq_ok h
    obtain ⟨hf1, hlfp⟩ := fingerprints_level_sound hf hlvl
    obtain ⟨hf', hrest⟩ := ih f1 hmid idx1 f' h1 hf1 h
    have huEq : args.val[idx.val] = u := by
      unfold Slice.index_usize at hu
      cases hg : args[idx]? with
      | none => rw [hg] at hu; simp at hu
      | some y =>
        rw [hg] at hu
        cases Result.ok_injective hu
        have hget : args.val[idx.val]? = some u := hg
        rw [List.getElem?_eq_getElem hltNat] at hget
        exact Option.some.inj hget
    have hidx1Val : idx1.val = idx.val + 1 := by
      have ha := UScalar.add_equiv idx 1#usize
      rw [hidx1] at ha; simp only [Result.match.ok] at ha
      have h1v : (1#usize).val = 1 := rfl; omega
    have hdrop : args.val.drop idx.val = u :: args.val.drop idx1.val := by
      rw [hidx1Val, ← huEq]
      exact List.drop_eq_getElem_cons hltNat
    rw [hdrop]
    exact ⟨hf', .cons hlfp hhmid hrest⟩
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hge : args.val.length ≤ idx.val := Nat.le_of_not_lt hlt
    rw [List.drop_eq_nil_of_le hge]
    exact ⟨hf, .nil⟩

private theorem fingerprints_expr_loop_sound {inp : parse.Input} :
    ∀ todo f i root t ev r f',
      i = inp → t = inp.t → ev = inp.env →
      FingerprintsValidFor inp f →
      declaration.identical.Fingerprints.expr_loop todo f i root t ev = Result.ok (r, f') →
      FingerprintsValidFor inp f' ∧ (∀ hv, r = .Ok hv → ExprFp inp root hv) := by
  partial_induct declaration.identical.Fingerprints.expr_loop
  intro loop ih todo f i root t ev r f' hi ht hev hf h
  cases hi; cases ht; cases hev
  dsimp only at h
  obtain ⟨⟨o, ret1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hf, fun hv heq => by cases core.result.Result.Ok.inj heq; exact hf.2.2.2 root i1 (fx_index_some hi1)⟩
  | some p =>
    rcases p with ⟨e, ready⟩
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsSpec :
        (∀ td, s = Sum.inl td → FingerprintsValidFor inp f) ∧
        (∀ f1 i1 r1 t1 e1 td1, s = Sum.inr (Sum.inl (f1, i1, r1, t1, e1, td1)) →
          i1 = inp ∧ r1 = root ∧ t1 = inp.t ∧ e1 = inp.env ∧ FingerprintsValidFor inp f1) ∧
        (∀ r1 f1, s = Sum.inr (Sum.inr (r1, f1)) →
          FingerprintsValidFor inp f1 ∧ ∀ hv, r1 = .Ok hv → False) := by
      clear h ih
      cases b with
      | true =>
        cases Result.ok_injective hs
        exact ⟨fun _ _ => hf, (fun _ _ _ _ _ _ hc => by cases hc), fun _ _ hc => by cases hc⟩
      | false =>
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs1
        obtain ⟨i1, hi1, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hi1
        obtain ⟨o1, ho1, hs⟩ := bind_eq_ok hs
        cases o1 with
        | none =>
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ _ _ hc => by cases hc), fun _ _ he => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj he))
            exact ⟨hf, fun _ hc => by cases hc⟩⟩
        | some node =>
          cases ready with
          | false =>
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            cases Result.ok_injective hs
            exact ⟨fun _ _ => hf, (fun _ _ _ _ _ _ hc => by cases hc), fun _ _ hc => by cases hc⟩
          | true =>
            obtain ⟨s2, hs2, hs⟩ := bind_eq_ok hs
            have hs2Spec :
                (∀ f1 td1 hv, s2 = Sum.inl (f1, td1, hv) →
                  FingerprintsValidFor inp f1 ∧ ExprFp inp e hv) ∧
                (∀ r1 f1, s2 = Sum.inr (r1, f1) →
                  FingerprintsValidFor inp f1 ∧ ∀ hv, r1 = .Ok hv → False) := by
              clear hs
              cases node with
              | Bound idx =>
                obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i4, hi4, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf, .bound ho1 (by simp only [hi3, hi4, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
              | Free idx =>
                obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i4, hi4, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf, .free ho1 (by simp only [hi3, hi4, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
              | «Sort» l =>
                obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨i3, f1⟩, hlvl, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                obtain ⟨hf1, hlfp⟩ := fingerprints_level_sound hf hlvl
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf1, .sort ho1 hlfp (by simp only [hi2, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
              | Const n us =>
                obtain ⟨sl, hsl, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨r1, f1⟩, hce, hs2⟩ := bind_eq_ok hs2
                unfold declaration.identical.Fingerprints.constant_expr at hce
                obtain ⟨⟨rc, fc⟩, hconst, hce⟩ := bind_eq_ok hce
                obtain ⟨hfc, hcfp⟩ := fingerprints_constant_sound hf hconst
                cases rc with
                | Err e0 =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hce)
                  cases Result.ok_injective hs2
                  exact ⟨(fun _ _ _ hc => by cases hc), fun _ _ he => by
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
                    exact ⟨hfc, fun _ hc => by cases hc⟩⟩
                | Ok hcVal =>
                  obtain ⟨i0, hi0, hce⟩ := bind_eq_ok hce
                  obtain ⟨i1, hi1, hce⟩ := bind_eq_ok hce
                  obtain ⟨i3, hi3, hce⟩ := bind_eq_ok hce
                  obtain ⟨h0, hh0, hce⟩ := bind_eq_ok hce
                  obtain ⟨⟨f2, h1⟩, hloop, hce⟩ := bind_eq_ok hce
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hce)
                  cases Result.ok_injective hs2
                  obtain ⟨hf2, hargs⟩ := fingerprints_constant_expr_loop_sound fc h0 0#usize f2 h1 hfc hloop
                  have h0v : (0#usize).val = 0 := rfl
                  rw [h0v, List.drop_zero] at hargs
                  exact ⟨(fun _ _ _ he => by
                    obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                    exact ⟨hf2, .const ho1 hsl (hcfp hcVal rfl)
                      (by simp only [hi0, hi1, hi3, hh0, bind_ok]) hargs⟩),
                    fun _ _ hc => by cases hc⟩
              | App a b1 =>
                obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i4, hi4, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i5, hi5, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf, .app ho1 (hf.2.2.2 a i3 (fx_index_some hi3))
                    (hf.2.2.2 b1 i5 (fx_index_some hi5)) (by simp only [hi2, hi4, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
              | Lam a b1 =>
                obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i4, hi4, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i5, hi5, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf, .lam ho1 (hf.2.2.2 a i3 (fx_index_some hi3))
                    (hf.2.2.2 b1 i5 (fx_index_some hi5)) (by simp only [hi2, hi4, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
              | Pi a b1 =>
                obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i4, hi4, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i5, hi5, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf, .pi ho1 (hf.2.2.2 a i3 (fx_index_some hi3))
                    (hf.2.2.2 b1 i5 (fx_index_some hi5)) (by simp only [hi2, hi4, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
              | Let a b1 c =>
                obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i4, hi4, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i5, hi5, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i6, hi6, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i7, hi7, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf, .letE ho1 (hf.2.2.2 a i3 (fx_index_some hi3))
                    (hf.2.2.2 b1 i5 (fx_index_some hi5)) (hf.2.2.2 c i7 (fx_index_some hi7))
                    (by simp only [hi2, hi4, hi6, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
              | Proj n idx a =>
                obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨rc, fc⟩, hconst, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hfc, hcfp⟩ := fingerprints_constant_sound hf hconst
                cases rc with
                | Err e0 =>
                  cases Result.ok_injective hs2
                  exact ⟨(fun _ _ _ hc => by cases hc), fun _ _ he => by
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
                    exact ⟨hfc, fun _ hc => by cases hc⟩⟩
                | Ok val =>
                  obtain ⟨i4, hi4, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨i5, hi5, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨i6, hi6, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨i7, hi7, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                  cases Result.ok_injective hs2
                  exact ⟨(fun _ _ _ he => by
                    obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                    exact ⟨hfc, .proj ho1 (hcfp val rfl) (hfc.2.2.2 a i7 (fx_index_some hi7))
                      (by simp only [hi3, hi4, hi5, hi6, hhv, bind_ok])⟩),
                    fun _ _ hc => by cases hc⟩
              | Nat n =>
                obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
                obtain ⟨bu, hbu, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf, .nat ho1 (by simp only [hi2, hbu, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
              | Str s3 =>
                obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
                obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
                obtain ⟨s5, hs5, hs2⟩ := bind_eq_ok hs2
                obtain ⟨s6, hs6, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf, .str ho1 (by simp only [hi2, hs4, hs5, hs6, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
            cases s2 with
            | inr p1 =>
              cases Result.ok_injective hs
              exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ _ _ hc => by cases hc), fun _ _ he => by
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj he))
                exact hs2Spec.2 p1.1 p1.2 rfl⟩
            | inl t1 =>
              rcases t1 with ⟨f1, td1, hv⟩
              obtain ⟨hf1, hefp⟩ := hs2Spec.1 f1 td1 hv rfl
              obtain ⟨⟨_, hm⟩, hins, hs⟩ := bind_eq_ok hs
              cases Result.ok_injective hs
              exact ⟨(fun _ hc => by cases hc), (fun f1' i1' r1' t1' e1' td1' he => by
                have h1 := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj he))
                have h2 := Prod.mk.inj h1.2
                have h3 := Prod.mk.inj h2.2
                have h4 := Prod.mk.inj h3.2
                have h5 := Prod.mk.inj h4.2
                rw [← h1.1, ← h2.1, ← h3.1, ← h4.1, ← h5.1]
                exact ⟨rfl, rfl, rfl, rfl,
                  ⟨hf1.1, hf1.2.1, hf1.2.2.1, fx_insert_preserves hf1.2.2.2 hefp hins⟩⟩),
                fun _ _ hc => by cases hc⟩
    cases s with
    | inl td => exact ih td f inp root inp.t inp.env r f' rfl rfl rfl (hsSpec.1 td rfl) h
    | inr s1 =>
      cases s1 with
      | inl t1 =>
        rcases t1 with ⟨f1, i1, r1, t1', e1, td1⟩
        obtain ⟨hi1, hr1, ht1, he1, hf1⟩ := hsSpec.2.1 f1 i1 r1 t1' e1 td1 rfl
        rw [hr1] at h
        exact ih td1 f1 i1 root t1' e1 r f' hi1 ht1 he1 hf1 h
      | inr p1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hf1, hnoOk⟩ := hsSpec.2.2 p1.1 p1.2 rfl
        exact ⟨hf1, fun hv hok => (hnoOk hv hok).elim⟩

/-- **Headline Theorem (`declaration.identical.fingerprint_of` Structural Soundness & Framing):**
On BOTH `.Ok fp` and `.Err e`, `fingerprint_of` mutates ONLY `inp.fingerprints`, preserves real
structural `FingerprintsValidFor`, proves **actual structural hash correctness**
(`r = .Ok fp → ExprFp inp' e fp ∧ ExprFp inp e fp`), and preserves `M4InputCoupled`,
`M1InputCoupled`, `WorldAgreesC`, and `EnvJournaled`. -/
theorem fingerprint_of_coupled {inp inp' : parse.Input} {e : U32} {T : M4Target}
    {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    (h : declaration.identical.fingerprint_of inp e = Result.ok (r, inp')) :
    inp' = { inp with fingerprints := inp'.fingerprints } ∧
    (FingerprintsValidFor inp inp.fingerprints →
      FingerprintsValidFor inp' inp'.fingerprints ∧
      (∀ fp, r = .Ok fp → ExprFp inp' e fp ∧ ExprFp inp e fp)) ∧
    (M4InputCoupled inp T → M4InputCoupled inp' T) ∧
    (M1InputCoupled inp T.base → M1InputCoupled inp' T.base) ∧
    (∀ {hE : EnvWF T.base.E},
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  unfold declaration.identical.fingerprint_of core.mem.take at h
  obtain ⟨⟨f0, f1⟩, htake, h⟩ := bind_eq_ok h
  obtain ⟨fdef, _, htake⟩ := bind_eq_ok htake
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htake)
  obtain ⟨⟨r1, f2⟩, hexpr, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hAgreeToDef : FingerprintsAgree inp { inp with fingerprints := fdef } :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
     fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl rfl]; exact hd⟩
  have hAgreeDefTo2 : FingerprintsAgree { inp with fingerprints := fdef } { inp with fingerprints := f2 } :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
     fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl rfl]; exact hd⟩
  have hAgreeDefTo0 : FingerprintsAgree { inp with fingerprints := fdef } inp :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
     fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl rfl]; exact hd⟩
  have hFpPres : FingerprintsValidFor inp inp.fingerprints →
      FingerprintsValidFor { inp with fingerprints := f2 } f2 ∧
      (∀ fp, r1 = .Ok fp → ExprFp { inp with fingerprints := f2 } e fp ∧ ExprFp inp e fp) := by
    intro hf
    unfold declaration.identical.Fingerprints.expr at hexpr
    obtain ⟨_, -, hexpr⟩ := bind_eq_ok hexpr
    obtain ⟨hf2, hres⟩ :=
      fingerprints_expr_loop_sound _ inp.fingerprints { inp with fingerprints := fdef } e inp.t inp.env r1 f2
        rfl rfl rfl (hf.mono hAgreeToDef) hexpr
    exact ⟨hf2.mono hAgreeDefTo2,
      fun fp hok => ⟨(hres fp hok).mono hAgreeDefTo2, (hres fp hok).mono hAgreeDefTo0⟩⟩
  refine ⟨rfl, hFpPres,
    fun hC => m4_coupled_reframe hC rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl rfl rfl rfl rfl rfl
      (fun _ hv => hv) (fun _ _ ho => ho) (fun ht => ht) (fun _ _ _ _ _ _ ho hi hm => ⟨ho, hi, hm⟩)
      (fun hf => (hFpPres hf).1) rfl rfl rfl rfl rfl,
    fun hC1 => hC1,
    fun hWA => hWA,
    fun _ hj => hj⟩

/-- `declaration.identical.Input.forget_fingerprints` resets `fingerprints` to default and
preserves `M4InputCoupled`, `M1InputCoupled`, `WorldAgreesC`, and `EnvJournaled`. -/
theorem forget_fingerprints_coupled {inp inp' : parse.Input} {T : M4Target}
    (h : declaration.identical.Input.forget_fingerprints inp = Result.ok inp') :
    inp' = { inp with fingerprints := inp'.fingerprints } ∧
    FingerprintsValidFor inp' inp'.fingerprints ∧
    (M4InputCoupled inp T → M4InputCoupled inp' T) ∧
    (M1InputCoupled inp T.base → M1InputCoupled inp' T.base) ∧
    (∀ {hE : EnvWF T.base.E},
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  unfold declaration.identical.Input.forget_fingerprints at h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hfv : FingerprintsValidFor { inp with fingerprints := f } f := FingerprintsValidFor.empty hf
  refine ⟨rfl, hfv,
    fun hC => m4_coupled_reframe hC rfl rfl rfl rfl rfl (fun _ h => h) rfl rfl rfl rfl rfl rfl rfl
      (fun _ hv => hv) (fun _ _ ho => ho) (fun ht => ht) (fun _ _ _ _ _ _ ho hi hm => ⟨ho, hi, hm⟩)
      (fun _ => hfv) rfl rfl rfl rfl rfl,
    fun hC1 => hC1,
    fun hWA => hWA,
    fun _ hj => hj⟩

/-! ### 6. View Metadata, `display_name`, and `declaration_name` Framing -/

/-- **Headline Theorem (`parse.views.Input.name_native_module` Framing):**
Only updates `views.{native_modules, native_indices}` on `.Ok ()` (and leaves `inp` unchanged on
`.Err`), preserving `M4InputCoupled`, `M1InputCoupled`, `WorldAgreesC`, and `EnvJournaled`. -/
theorem name_native_module_coupled {inp inp' : parse.Input} {module : U32} {nm : Str}
    {T : M4Target} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.views.Input.name_native_module inp module nm = Result.ok (r, inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.context = inp.context ∧
    inp'.context_reset = inp.context_reset ∧
    inp'.generations = inp.generations ∧ inp'.root = inp.root ∧
    inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
    inp'.views.minted = inp.views.minted ∧ inp'.views.copies = inp.views.copies ∧
    inp'.views.closures = inp.views.closures ∧
    inp'.views.partial_definitions = inp.views.partial_definitions ∧
    inp'.views.owner = inp.views.owner ∧ inp'.views.base = inp.views.base ∧
    inp'.views.declaration_rows = inp.views.declaration_rows ∧
    inp'.views.identities = inp.views.identities ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
    inp'.pending_batch = inp.pending_batch ∧ inp'.stores = inp.stores ∧
    inp'.checks = inp.checks ∧ inp'.jobs = inp.jobs ∧ inp'.fingerprints = inp.fingerprints ∧
    (M4InputCoupled inp T → M4InputCoupled inp' T) ∧
    (M1InputCoupled inp T.base → M1InputCoupled inp' T.base) ∧
    (∀ {hE : EnvWF T.base.E},
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  have hFields :
      inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.context = inp.context ∧
      inp'.context_reset = inp.context_reset ∧
      inp'.generations = inp.generations ∧ inp'.root = inp.root ∧
      inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
      inp'.views.minted = inp.views.minted ∧ inp'.views.copies = inp.views.copies ∧
      inp'.views.copy_of = inp.views.copy_of ∧ inp'.views.modules = inp.views.modules ∧
      inp'.views.closures = inp.views.closures ∧
      inp'.views.partial_definitions = inp.views.partial_definitions ∧
      inp'.views.owner = inp.views.owner ∧ inp'.views.base = inp.views.base ∧
      inp'.views.declaration_rows = inp.views.declaration_rows ∧
      inp'.views.identities = inp.views.identities ∧
      inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
      inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch ∧
      inp'.stores = inp.stores ∧ inp'.checks = inp.checks ∧ inp'.jobs = inp.jobs ∧
      inp'.fingerprints = inp.fingerprints := by
    unfold parse.views.Input.name_native_module at h
    unwind h
    all_goals (obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl)
  obtain ⟨ht, hev, hctx, hcr, hgen, hroot, hcur, hloc, hmint, hcop, hcopOf, hmod, hclo, hpdef, how, hba, hdr, hid,
    htx, htf, hpend, hpb, hst, hchk, hjb, hfp⟩ := hFields
  have hFpa : FingerprintsAgree inp inp' := by
    refine ⟨fun _ _ hx => by rw [ht]; exact hx, fun _ _ hx => by rw [ht]; exact hx,
      fun _ _ hx => by rw [hev]; exact hx, fun n d hd => ?_⟩
    rw [declaration_identity_congr n (by rw [hev]) hdr how hba hid]
    exact hd
  have hVis : ∀ n, ViewVisible inp n → ViewVisible inp' n := fun n hv => by
    unfold ViewVisible parse.views.ModuleViews.visible parse.views.ModuleViews.includes at hv ⊢
    rw [hcur, how, hclo]; exact hv
  have hSpEq : ∀ text, parse.views.Input.spelling inp' text = parse.views.Input.spelling inp text := fun text => by
    unfold parse.views.Input.spelling parse.views.Input.visible_constant parse.views.ModuleViews.visible
      parse.views.ModuleViews.includes env.Environment.impl.name_map env.Environment.impl.decls
    rw [hev, hcur, hloc, how, hclo]
  refine ⟨ht, hev, hctx, hcr, hgen, hroot, hcur, hloc, hmint, hcop, hclo, hpdef, how, hba, hdr, hid,
    htx, htf, hpb, hst, hchk, hjb, hfp,
    fun hC => m4_coupled_reframe hC hroot ht hev hctx hgen
      (fun c hc => ⟨hc.1, by rw [hgen]; exact hc.2.1,
        fun h0 => (hc.2.2.1 (by rw [← hcr]; exact h0)).trans hctx.symm,
        fun h0 => let ⟨hsp, hnew⟩ := hc.2.2.2 (by rw [← hcr]; exact h0); ⟨spellingNames_congr hSpEq hsp, hnew⟩⟩)
      htf hcur hloc hmint hcop hcopOf hpdef hVis (fun _ _ ho => by rw [how]; exact ho)
      (fun ⟨t1, t2, t3, t4, t5⟩ => ⟨by rw [hloc]; exact t1, by rw [hev]; exact t2,
        by rw [how]; exact t3, fun cur hc => by rw [hclo]; exact t4 cur (hcur.symm.trans hc),
        by rw [hclo]; exact t5⟩)
      (fun _ _ _ _ _ _ ho hi hm => ⟨by rw [how]; exact ho,
        by unfold parse.views.ModuleViews.includes at hi ⊢; rw [hclo]; exact hi,
        by rw [hmod]; exact hm⟩)
      (fun hf => by rw [hfp]; exact hf.mono hFpa) hpend hpb hst hchk hjb,
    fun hC1 => by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwC, hvwL,
        htf0, hpb0, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC1
      exact ⟨rows, by rw [ht]; exact hok, by rw [ht]; exact hlw, by rw [ht]; exact hinst,
        by rw [hev]; exact hnt, by rw [ht, hev, hctx]; exact hE,
        by rw [hctx]; exact hlive, by rw [hctx, hgen]; exact hgenLe,
        by rw [hev, hctx]; exact hknOK, by rw [hcur]; exact hvwC, by rw [hloc]; exact hvwL,
        by rw [htf]; exact htf0, by rw [hpb]; exact hpb0,
        fun s hs => by
          rw [hst] at hs
          rcases hStores s hs with hN | ⟨ctx, G, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
          · exact Or.inl hN
          · exact Or.inr ⟨ctx, G, a1, a2, by rw [hgen]; exact a3, by rw [hctx]; exact a4,
              by rw [hjb]; exact a5, by rw [hev]; exact a6, by rw [ht, hev]; exact a7,
              by rw [ht, hev]; exact a8, a9⟩,
        by rw [hchk]; exact hChkInv,
        fun job hj => by
          rw [hjb] at hj
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hJobsInv job hj
          exact ⟨a1, a2, a3, a4, by rw [hgen]; exact a5, by rw [hctx]; exact a6,
            by rw [hev]; exact a7, by rw [ht, hev]; exact a8⟩,
        by rw [hjb]; exact hJobsUniq,
        fun n d hr hu hp => by rw [hjb]; exact hCov n d hr hu hp⟩,
    fun hWA => worldAgreesC_reframe_same hWA ht hev hctx,
    fun _ hj => by rw [hev]; exact hj⟩

/-! #### `parse.views.Input.base_modules` -/

/-- Exact `k`-push extension relation on `storage.Base α`, used to prove that `base_modules`'s
error-path undo loop (`remove_last_module` × `k`) restores `identities` and `closures` verbatim. -/
inductive BasePushed {α : Type} : storage.Base α → Nat → storage.Base α → Prop where
  | zero {b} : BasePushed b 0 b
  | succ {b b₁ b₂ k x} : BasePushed b k b₁ → storage.Base.push b₁ x = Result.ok b₂ →
      BasePushed b (k + 1) b₂

theorem BasePushed.pop_one {α : Type} {b b₂ b₁ : storage.Base α} {k : Nat} {x : Option α}
    (hp : BasePushed b (k + 1) b₂) (hpop : storage.Base.pop b₂ = Result.ok (x, b₁)) :
    BasePushed b k b₁ := by
  cases hp with
  | succ hp' hpush =>
    rw [base_push_pop_eq hpush hpop]
    exact hp'

theorem BasePushed.index_mono {α : Type} {b b' : storage.Base α} {k : Nat}
    (hp : BasePushed b k b') {i : Usize} {v : α}
    (h : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index b i = Result.ok v) :
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index b' i = Result.ok v := by
  induction hp with
  | zero => exact h
  | succ _ hpush ih => exact base_push_index_mono hpush ih

theorem BasePushed.lenWF {α : Type} {b b' : storage.Base α} {k : Nat}
    (hp : BasePushed b k b') (hwf : BaseLenWF b) : BaseLenWF b' := by
  induction hp with
  | zero => exact hwf
  | succ _ hpush ih => exact (base_push_extends_and_index ih hpush).1.2.1

private theorem add_module_loop_frame {imports : Slice U32} {mv : parse.views.ModuleViews}
    {module : U32} :
    ∀ (closure : alloc.vec.Vec U64) (parents : alloc.vec.Vec U32) (i : Usize) res,
      parse.views.ModuleViews.add_module_loop imports mv module closure parents i = Result.ok res →
      (∀ e mv', res = .inl (e, mv') → mv' = mv) ∧
      (∀ mv' c' p', res = .inr (mv', c', p') → mv' = mv) := by
  partial_induct parse.views.ModuleViews.add_module_loop
  intro loop ih closure parents i res h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨fun _ _ he => (Prod.mk.inj (Sum.inl.inj he)).2.symm, fun _ _ _ he => by cases he⟩
    | some o1 =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact ih _ _ _ res h
  · cases Result.ok_injective h
    exact ⟨(fun _ _ he => by cases he), fun _ _ _ he => (Prod.mk.inj (Sum.inr.inj he)).1.symm⟩

theorem add_module_views_frame {mv mv' : parse.views.ModuleViews} {module : U32}
    {nm : Str} {imports : Slice U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : parse.views.ModuleViews.add_module mv module nm imports = Result.ok (r, mv')) :
    mv'.current = mv.current ∧ mv'.«local» = mv.«local» ∧
    mv'.minted = mv.minted ∧ mv'.copies = mv.copies ∧ mv'.copy_of = mv.copy_of ∧
    mv'.partial_definitions = mv.partial_definitions ∧ mv'.owner = mv.owner ∧
    mv'.base = mv.base ∧ mv'.declaration_rows = mv.declaration_rows ∧
    (∀ e, r = .Err e → mv' = mv) ∧
    (∀ ord, r = .Ok ord →
      ord.val = mv.closures.len.val ∧
      mapGetU32 mv.modules module = Result.ok none ∧
      (∀ q, mapGetU32 mv'.modules q = if q = module then Result.ok (some ord) else mapGetU32 mv.modules q) ∧
      (∃ cl, storage.Base.push mv.closures cl = Result.ok mv'.closures) ∧
      (∃ id, storage.Base.push mv.identities id = Result.ok mv'.identities)) := by
  unfold parse.views.ModuleViews.add_module at h
  obtain ⟨b, hbMod, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ he => by cases he⟩
  | false =>
    have hModNone : mapGetU32 mv.modules module = Result.ok none := by
      unfold storage.Map.contains_key at hbMod
      obtain ⟨o, ho, hbMod⟩ := bind_eq_ok hbMod
      cases o with
      | none => exact ho
      | some _ => cases Result.ok_injective hbMod
    obtain ⟨b1, _, h⟩ := bind_eq_ok h
    cases b1 with
    | true =>
      iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ he => by cases he⟩
    | false =>
      obtain ⟨iLen, hiLen, h⟩ := bind_eq_ok h
      obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ he => by cases he⟩
      | Ok val =>
        have hValLen : val.val = mv.closures.len.val := by
          unfold storage.Base.impl.len at hiLen
          cases Result.ok_injective hiLen
          obtain ⟨r', hr', hP⟩ := spec_exists
            (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec mv.closures.len)
          rw [hr'] at hr0
          cases Result.ok_injective hr0
          by_cases hb : mv.closures.len.val ≤ U32.max
          · obtain ⟨x, rfl, hx⟩ := hP.1 hb
            unfold core.result.Result.map_err at hr1
            cases Result.ok_injective hr1
            exact hx
          · rw [hP.2 (by omega)] at hr1
            unfold core.result.Result.map_err at hr1
            obtain ⟨_, _, hr1⟩ := bind_eq_ok hr1
            cases Result.ok_injective hr1
        simp only [lift, bind_ok] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h1⟩ := bind_eq_ok h
        have hloop := add_module_loop_frame _ _ _ s hs
        cases s with
        | inl p =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
          rw [hloop.1 p.1 p.2 rfl]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ he => by cases he⟩
        | inr t =>
          rcases t with ⟨mv1, cl2, pa1⟩
          have hmv1 := hloop.2 mv1 cl2 pa1 rfl
          subst hmv1
          obtain ⟨b2, hb2, h1⟩ := bind_eq_ok h1
          obtain ⟨_, _, h1⟩ := bind_eq_ok h1
          obtain ⟨o1, _, h1⟩ := bind_eq_ok h1
          obtain ⟨b3, hb3, h1⟩ := bind_eq_ok h1
          obtain ⟨mMod, hmMod, h1⟩ := bind_eq_ok h1
          iterate 4 obtain ⟨_, _, h1⟩ := bind_eq_ok h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
          have hgetMod : ∀ q, mapGetU32 mMod q = if q = module then Result.ok (some val) else mapGetU32 mv1.modules q :=
            fun q => by
              unfold mapGetU32
              have hg := map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32
                U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
                U32.Insts.Leap_kernelStorageStableHash (B := core.borrow.Borrow.Blanket U32) (f := id)
                core.clone.CloneU32 lawfulEq_U32 (fun _ => rfl) lawfulEq_U32 hmMod q
              simpa using hg
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            (fun _ he => by cases he), fun ord hord => by
              cases core.result.Result.Ok.inj hord
              exact ⟨hValLen, hModNone, hgetMod, ⟨cl2, hb2⟩, ⟨o1, hb3⟩⟩⟩

theorem remove_last_module_views_frame {mv mv' : parse.views.ModuleViews} {m : U32}
    (h : parse.views.ModuleViews.remove_last_module mv m = Result.ok mv') :
    mv'.current = mv.current ∧ mv'.«local» = mv.«local» ∧
    mv'.minted = mv.minted ∧ mv'.copies = mv.copies ∧ mv'.copy_of = mv.copy_of ∧
    mv'.partial_definitions = mv.partial_definitions ∧ mv'.owner = mv.owner ∧
    mv'.base = mv.base ∧ mv'.declaration_rows = mv.declaration_rows ∧
    (∀ q, q ≠ m → mapGetU32 mv'.modules q = mapGetU32 mv.modules q) ∧
    (∃ cl, storage.Base.pop mv.closures = Result.ok (cl, mv'.closures)) ∧
    (∃ id, storage.Base.pop mv.identities = Result.ok (id, mv'.identities)) := by
  unfold parse.views.ModuleViews.remove_last_module at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, mMod⟩, hmMod, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨id, b1⟩, hb1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨cl, b3⟩, hb3, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hrm : ∀ q, q ≠ m → mapGetU32 mMod q = mapGetU32 mv.modules q := fun q hne => by
    unfold mapGetU32
    have hgr := map_get_remove U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      (lawfulKey_U32) hmMod q
    simpa [hne] using hgr
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrm, ⟨cl, hb3⟩, ⟨id, hb1⟩⟩

private theorem base_modules_undo_frame
    {c₀ : storage.Base (alloc.vec.Vec U64)} {id₀ : storage.Base (Option Str)}
    {m₀ : storage.Map U32 U32} :
    ∀ (inp : parse.Input) (k : Usize) (inp' : parse.Input),
      BasePushed c₀ k.val inp.views.closures →
      BasePushed id₀ k.val inp.views.identities →
      (∀ q v, mapGetU32 m₀ q = Result.ok (some v) → k.val ≤ q.val ∧ mapGetU32 inp.views.modules q = Result.ok (some v)) →
      parse.views.Input.base_modules_loop0_loop0 inp k = Result.ok inp' →
      inp' = { inp with views := inp'.views } ∧
      inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
      inp'.views.minted = inp.views.minted ∧ inp'.views.copies = inp.views.copies ∧
      inp'.views.copy_of = inp.views.copy_of ∧
      inp'.views.partial_definitions = inp.views.partial_definitions ∧
      inp'.views.owner = inp.views.owner ∧ inp'.views.base = inp.views.base ∧
      inp'.views.declaration_rows = inp.views.declaration_rows ∧
      (∀ q v, mapGetU32 m₀ q = Result.ok (some v) → mapGetU32 inp'.views.modules q = Result.ok (some v)) ∧
      inp'.views.closures = c₀ ∧ inp'.views.identities = id₀ := by
  partial_induct parse.views.Input.base_modules_loop0_loop0
  intro loop ih inp k inp' hpc hpi hmod h
  dsimp only at h
  split at h
  · rename_i hgt
    obtain ⟨k1, hk1, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨mv1, hrm, h⟩ := bind_eq_ok h
    obtain ⟨h1, h2, h3, h4, h4c, h5, h6, h7, h8, hrmM, ⟨_, hpopC⟩, ⟨_, hpopI⟩⟩ := remove_last_module_views_frame hrm
    have hkEq : k.val = k1.val + 1 := by
      have ha := UScalar.sub_equiv k 1#usize
      rw [hk1] at ha; simp only [Result.match.ok] at ha
      have h1v : (1#usize).val = 1 := rfl
      have hpos : 0 < k.val := by scalar_tac
      omega
    have hpc1 : BasePushed c₀ k1.val mv1.closures := (hkEq ▸ hpc).pop_one hpopC
    have hpi1 : BasePushed id₀ k1.val mv1.identities := (hkEq ▸ hpi).pop_one hpopI
    have hmod1 : ∀ q v, mapGetU32 m₀ q = Result.ok (some v) →
        k1.val ≤ q.val ∧ mapGetU32 mv1.modules q = Result.ok (some v) := by
      intro q v hq
      obtain ⟨hge, hm⟩ := hmod q v hq
      have hne : q ≠ UScalar.cast .U32 k1 := by
        intro heq; have hv := congrArg UScalar.val heq
        have hcv : (UScalar.cast .U32 k1).val = k1.val % 2 ^ 32 := by
          change (BitVec.setWidth 32 k1.bv).toNat = k1.bv.toNat % 2 ^ 32
          rw [BitVec.toNat_setWidth]
        have : k1.val % 2 ^ 32 ≤ k1.val := Nat.mod_le _ _
        omega
      exact ⟨by omega, (hrmM q hne).trans hm⟩
    obtain ⟨heq, g1, g2, g3, g4, g4c, g5, g6, g7, g8, gMod, gc, gi⟩ :=
      ih { inp with views := mv1 } k1 inp' hpc1 hpi1 hmod1 h
    exact ⟨by rw [heq], g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g4c.trans h4c,
      g5.trans h5, g6.trans h6, g7.trans h7, g8.trans h8, gMod, gc, gi⟩
  · rename_i hle
    cases Result.ok_injective h
    have hk0 : k.val = 0 := by scalar_tac
    rw [hk0] at hpc hpi
    cases hpc; cases hpi
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun q v hq => (hmod q v hq).2, rfl, rfl⟩

private theorem base_modules_loop_frame (modules : Slice (String × alloc.vec.Vec U32))
    {c₀ : storage.Base (alloc.vec.Vec U64)} {id₀ : storage.Base (Option Str)}
    {m₀ : storage.Map U32 U32} :
    ∀ (inp : parse.Input) (k : Usize) res,
      BasePushed c₀ k.val inp.views.closures →
      BasePushed id₀ k.val inp.views.identities →
      (∀ q v, mapGetU32 m₀ q = Result.ok (some v) → k.val ≤ q.val ∧ mapGetU32 inp.views.modules q = Result.ok (some v)) →
      parse.views.Input.base_modules_loop0 modules inp k = Result.ok res →
      let inp' := match res with | .inl (_, x) => x | .inr x => x
      inp' = { inp with views := inp'.views } ∧
      inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
      inp'.views.minted = inp.views.minted ∧ inp'.views.copies = inp.views.copies ∧
      inp'.views.copy_of = inp.views.copy_of ∧
      inp'.views.partial_definitions = inp.views.partial_definitions ∧
      inp'.views.owner = inp.views.owner ∧ inp'.views.base = inp.views.base ∧
      inp'.views.declaration_rows = inp.views.declaration_rows ∧
      (∀ q v, mapGetU32 m₀ q = Result.ok (some v) → mapGetU32 inp'.views.modules q = Result.ok (some v)) ∧
      (match res with
       | .inl (_, x) => x.views.closures = c₀ ∧ x.views.identities = id₀
       | .inr x => ∃ n, BasePushed c₀ n x.views.closures ∧ BasePushed id₀ n x.views.identities) := by
  partial_induct parse.views.Input.base_modules_loop0
  intro loop ih inp k res hpc hpi hmod h
  dsimp only at h
  split at h
  · obtain ⟨⟨nm, imps⟩, _, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨s, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, mv1⟩, hadd, h⟩ := bind_eq_ok h
    obtain ⟨h1, h2, h3, h4, h4c, h5, h6, h7, h8, hErrEq, hOkPush⟩ := add_module_views_frame hadd
    cases r with
    | Ok ord =>
      obtain ⟨_, hModNone, hModGet, ⟨cl, hpushC⟩, ⟨id, hpushI⟩⟩ := hOkPush ord rfl
      obtain ⟨k1, hk1, h⟩ := bind_eq_ok h
      have hk1v : k1.val = k.val + 1 := by
        have ha := UScalar.add_equiv k 1#usize
        rw [hk1] at ha; simp only [Result.match.ok] at ha
        have h1v : (1#usize).val = 1 := rfl; omega
      have hpc1 : BasePushed c₀ k1.val mv1.closures := hk1v ▸ BasePushed.succ hpc hpushC
      have hpi1 : BasePushed id₀ k1.val mv1.identities := hk1v ▸ BasePushed.succ hpi hpushI
      have hmod1 : ∀ q v, mapGetU32 m₀ q = Result.ok (some v) →
          k1.val ≤ q.val ∧ mapGetU32 mv1.modules q = Result.ok (some v) := by
        intro q v hq
        obtain ⟨hge, hm⟩ := hmod q v hq
        have hne : q ≠ UScalar.cast .U32 k := by
          intro heq; subst heq
          have := Result.ok_injective (hm.symm.trans hModNone); cases this
        have hqgt : k.val < q.val := by
          by_contra hle
          have hEqVal : q.val = k.val := by omega
          apply hne
          apply UScalar.eq_of_val_eq
          have hcv : (UScalar.cast .U32 k).val = k.val % 2 ^ 32 := by
            change (BitVec.setWidth 32 k.bv).toNat = k.bv.toNat % 2 ^ 32
            rw [BitVec.toNat_setWidth]
          rw [hcv]
          have hqLt : q.val < 2 ^ 32 := q.hBounds
          rw [Nat.mod_eq_of_lt (by omega)]
          exact hEqVal
        exact ⟨by omega, by rw [hModGet q]; simp only [hne, ↓reduceIte]; exact hm⟩
      have hrec := ih { inp with views := mv1 } k1 res hpc1 hpi1 hmod1 h
      dsimp only at hrec ⊢
      obtain ⟨heq, g1, g2, g3, g4, g4c, g5, g6, g7, g8, gMod, gRest⟩ := hrec
      exact ⟨by rw [heq], g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g4c.trans h4c,
        g5.trans h5, g6.trans h6, g7.trans h7, g8.trans h8, gMod, gRest⟩
    | Err e =>
      have hmv1Eq : mv1 = inp.views := hErrEq e rfl
      subst hmv1Eq
      obtain ⟨inp1, hundo, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      dsimp only
      obtain ⟨heq, g1, g2, g3, g4, g4c, g5, g6, g7, g8, gMod, gc, gi⟩ :=
        base_modules_undo_frame inp k inp1 hpc hpi hmod hundo
      exact ⟨heq, g1, g2, g3, g4, g4c, g5, g6, g7, g8, gMod, ⟨gc, gi⟩⟩
  · cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun q v hq => (hmod q v hq).2, ⟨k.val, hpc, hpi⟩⟩

private theorem input_fields_of_views {a b : parse.Input} (h : a = { b with views := a.views }) :
    a.t = b.t ∧ a.env = b.env ∧ a.context = b.context ∧ a.context_reset = b.context_reset ∧
    a.generations = b.generations ∧ a.root = b.root ∧ a.transaction = b.transaction ∧
    a.transaction_failed = b.transaction_failed ∧ a.pending = b.pending ∧
    a.pending_batch = b.pending_batch ∧ a.stores = b.stores ∧ a.checks = b.checks ∧
    a.jobs = b.jobs ∧ a.fingerprints = b.fingerprints := by
  rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem input_fields_of_fp {a b : parse.Input} (h : a = { b with fingerprints := a.fingerprints }) :
    a.t = b.t ∧ a.env = b.env ∧ a.context = b.context ∧ a.context_reset = b.context_reset ∧
    a.generations = b.generations ∧ a.root = b.root ∧ a.views = b.views ∧
    a.transaction = b.transaction ∧ a.transaction_failed = b.transaction_failed ∧
    a.pending = b.pending ∧ a.pending_batch = b.pending_batch ∧ a.stores = b.stores ∧
    a.checks = b.checks ∧ a.jobs = b.jobs := by
  rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem base_modules_core {inp inp' : parse.Input}
    {modules : Slice (String × alloc.vec.Vec U32)} {T : M4Target}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.views.Input.base_modules inp modules = Result.ok (r, inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.context = inp.context ∧
    inp'.context_reset = inp.context_reset ∧
    inp'.generations = inp.generations ∧ inp'.root = inp.root ∧
    inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
    inp'.views.minted = inp.views.minted ∧ inp'.views.copies = inp.views.copies ∧
    inp'.views.copy_of = inp.views.copy_of ∧
    inp'.views.partial_definitions = inp.views.partial_definitions ∧
    inp'.views.owner = inp.views.owner ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
    inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch ∧
    inp'.stores = inp.stores ∧ inp'.checks = inp.checks ∧ inp'.jobs = inp.jobs ∧
    (∀ q v, mapGetU32 inp.views.modules q = Result.ok (some v) →
      mapGetU32 inp'.views.modules q = Result.ok (some v)) ∧
    (∀ cur ow, parse.views.ModuleViews.includes inp.views cur ow = Result.ok true →
      parse.views.ModuleViews.includes inp'.views cur ow = Result.ok true) ∧
    (∀ cur ow, parse.views.ModuleViews.includes inp.views cur ow = Result.ok false →
      parse.views.ModuleViews.includes inp'.views cur ow = Result.ok false) ∧
    (ViewsMapsTotal inp → ViewsMapsTotal inp') ∧
    (FingerprintsValidFor inp inp.fingerprints → FingerprintsValidFor inp' inp'.fingerprints) := by
  have hRefl : inp' = inp →
      inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.context = inp.context ∧
      inp'.context_reset = inp.context_reset ∧
      inp'.generations = inp.generations ∧ inp'.root = inp.root ∧
      inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
      inp'.views.minted = inp.views.minted ∧ inp'.views.copies = inp.views.copies ∧
      inp'.views.copy_of = inp.views.copy_of ∧
      inp'.views.partial_definitions = inp.views.partial_definitions ∧
      inp'.views.owner = inp.views.owner ∧
      inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
      inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch ∧
      inp'.stores = inp.stores ∧ inp'.checks = inp.checks ∧ inp'.jobs = inp.jobs ∧
      (∀ q v, mapGetU32 inp.views.modules q = Result.ok (some v) →
        mapGetU32 inp'.views.modules q = Result.ok (some v)) ∧
      (∀ cur ow, parse.views.ModuleViews.includes inp.views cur ow = Result.ok true →
        parse.views.ModuleViews.includes inp'.views cur ow = Result.ok true) ∧
      (∀ cur ow, parse.views.ModuleViews.includes inp.views cur ow = Result.ok false →
        parse.views.ModuleViews.includes inp'.views cur ow = Result.ok false) ∧
      (ViewsMapsTotal inp → ViewsMapsTotal inp') ∧
      (FingerprintsValidFor inp inp.fingerprints → FingerprintsValidFor inp' inp'.fingerprints) := by
    rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, fun _ _ hm => hm, fun _ _ hi => hi, fun _ _ hi => hi, id, id⟩
  unfold parse.views.Input.base_modules at h
  obtain ⟨rdy, _, h⟩ := bind_eq_ok h
  cases rdy with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hRefl rfl
  | Ok _ =>
    obtain ⟨len, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hRefl rfl
    · obtain ⟨s, hs, h⟩ := bind_eq_ok h
      have hloop := base_modules_loop_frame modules inp 0#usize s BasePushed.zero BasePushed.zero
        (fun _ _ hq => ⟨Nat.zero_le _, hq⟩) hs
      cases s with
      | inl p =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        dsimp only at hloop
        obtain ⟨heq, h1, h2, h3, h4, h4c, h5, h6, h7, h8, hMod, hclo, hid⟩ := hloop
        obtain ⟨ht, hev, hctx, hcr, hgen, hroot, htx, htf, hpend, hpb, hst, hchk, hjb, hfp'⟩ :=
          input_fields_of_views heq
        have hFpa : FingerprintsAgree inp p.2 := by
          refine ⟨fun _ _ hx => by rw [ht]; exact hx, fun _ _ hx => by rw [ht]; exact hx,
            fun _ _ hx => by rw [hev]; exact hx, fun n d hd => ?_⟩
          rw [declaration_identity_congr n (congrArg env.Environment.decls hev) h8 h6 h7 hid]
          exact hd
        refine ⟨ht, hev, hctx, hcr, hgen, hroot, h1, h2, h3, h4, h4c, h5, h6,
          htx, htf, hpend, hpb, hst, hchk, hjb, hMod,
          (fun cur ow hi => by unfold parse.views.ModuleViews.includes at hi ⊢; rw [hclo]; exact hi),
          (fun cur ow hi => by unfold parse.views.ModuleViews.includes at hi ⊢; rw [hclo]; exact hi),
          (fun ⟨t1, t2, t3, t4, t5⟩ => ⟨by rw [h2]; exact t1, by rw [hev]; exact t2,
            by rw [h6]; exact t3, fun cur hc => by rw [hclo]; exact t4 cur (h1.symm.trans hc),
            by rw [hclo]; exact t5⟩),
          fun hf => by rw [hfp']; exact hf.mono hFpa⟩
      | inr i1 =>
        dsimp only at hloop
        obtain ⟨heq, h1, h2, h3, h4, h4c, h5, h6, _, _, hMod, ⟨_, hpc, _⟩⟩ := hloop
        obtain ⟨self1, hff, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hfeq, hfv, _, _, _, _⟩ := forget_fingerprints_coupled (T := T) hff
        obtain ⟨ht0, hev0, hctx0, hcr0, hgen0, hroot0, htx0, htf0, hpend0, hpb0, hst0, hchk0, hjb0, _⟩ :=
          input_fields_of_views heq
        obtain ⟨ht1, hev1, hctx1, hcr1, hgen1, hroot1, hvwEq, htx1, htf1, hpend1, hpb1, hst1, hchk1, hjb1⟩ :=
          input_fields_of_fp hfeq
        have hev : self1.env = inp.env := hev1.trans hev0
        have hIncMono : ∀ cur ow b, parse.views.ModuleViews.includes inp.views cur ow = Result.ok b →
            parse.views.ModuleViews.includes self1.views cur ow = Result.ok b := by
          intro cur ow b hi
          unfold parse.views.ModuleViews.includes at hi ⊢
          simp only [lift, bind_ok] at hi ⊢
          obtain ⟨cl, hcl, hi⟩ := bind_eq_ok hi
          have hcl' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index self1.views.closures
              (UScalar.cast .Usize cur) = Result.ok cl := by
            rw [hvwEq]; exact hpc.index_mono hcl
          rw [hcl', bind_ok]
          exact hi
        refine ⟨ht1.trans ht0, hev, hctx1.trans hctx0, hcr1.trans hcr0, hgen1.trans hgen0,
          hroot1.trans hroot0, by rw [hvwEq]; exact h1, by rw [hvwEq]; exact h2,
          by rw [hvwEq]; exact h3, by rw [hvwEq]; exact h4, by rw [hvwEq]; exact h4c,
          by rw [hvwEq]; exact h5, by rw [hvwEq]; exact h6, htx1.trans htx0, htf1.trans htf0,
          hpend1.trans hpend0, hpb1.trans hpb0, hst1.trans hst0, hchk1.trans hchk0,
          hjb1.trans hjb0,
          (fun q v hq => by rw [hvwEq]; exact hMod q v hq),
          (fun cur ow hi => hIncMono cur ow true hi),
          (fun cur ow hi => hIncMono cur ow false hi),
          (fun ⟨t1, t2, t3, t4, t5⟩ => ⟨by rw [hvwEq, h2]; exact t1,
            by rw [hev]; exact t2,
            by rw [hvwEq, h6]; exact t3,
            fun cur hc => let ⟨cl, hcl⟩ := t4 cur (h1.symm.trans (by rw [hvwEq] at hc; exact hc))
              ⟨cl, by rw [hvwEq]; exact hpc.index_mono hcl⟩,
            by rw [hvwEq]; exact hpc.lenWF t5⟩),
          fun _ => hfv⟩

private theorem spelling_step_of_visible {inp inp' : parse.Input}
    (hev : inp'.env = inp.env) (hloc : inp'.views.«local» = inp.views.«local»)
    (hVisB : ∀ n b, parse.views.ModuleViews.visible inp.views n = Result.ok b →
      parse.views.ModuleViews.visible inp'.views n = Result.ok b)
    (text : Str) (o : Option U32)
    (hsp : parse.views.Input.spelling inp text = Result.ok o) :
    parse.views.Input.spelling inp' text = Result.ok o := by
  unfold parse.views.Input.spelling at hsp ⊢
  obtain ⟨m, hm, hsp⟩ := bind_eq_ok hsp
  have hm' : env.Environment.impl.name_map inp'.env = Result.ok m := by rw [hev]; exact hm
  refine (bind_of_ok hm').trans ?_
  obtain ⟨o0, ho0, hsp⟩ := bind_eq_ok hsp
  refine (bind_of_ok ho0).trans ?_
  cases o0 with
  | none => exact hsp
  | some n =>
    dsimp only at hsp ⊢
    obtain ⟨vis, hvis, hsp⟩ := bind_eq_ok hsp
    have hvis' : parse.views.Input.visible_constant inp' n = Result.ok vis := by
      unfold parse.views.Input.visible_constant at hvis ⊢; rw [hloc]; exact hvis
    refine (bind_of_ok hvis').trans ?_
    by_cases hveq : vis = n
    · subst hveq; simp only [↓reduceIte] at hsp ⊢
      obtain ⟨m1, hm1, hsp⟩ := bind_eq_ok hsp
      have hm1' : env.Environment.impl.decls inp'.env = Result.ok m1 := by rw [hev]; exact hm1
      refine (bind_of_ok hm1').trans ?_
      obtain ⟨b0, hb0, hsp⟩ := bind_eq_ok hsp
      refine (bind_of_ok hb0).trans ?_
      cases b0 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hsp ⊢
        exact hsp
      | true =>
        simp only [↓reduceIte] at hsp ⊢
        obtain ⟨b1, hb1, hsp⟩ := bind_eq_ok hsp
        refine (bind_of_ok (hVisB vis b1 hb1)).trans ?_
        exact hsp
    · simp only [hveq, ↓reduceIte] at hsp ⊢; exact hsp

/-- **Headline Theorem (`parse.views.Input.base_modules` Framing — Unconditional on `.Ok` and `.Err`):**
On `.Ok ()`, registers base modules in `views` and forgets `fingerprints`; on `.Err`, undoes every
inserted base module (restoring `views.closures` and `views.identities` verbatim via `BasePushed`).
Preserves `M4InputCoupled`, `M1InputCoupled`, `WorldAgreesC`, and `EnvJournaled` unconditionally on
both `.Ok ()` and `.Err e`. -/
theorem base_modules_coupled {inp inp' : parse.Input}
    {modules : Slice (String × alloc.vec.Vec U32)} {T : M4Target}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.views.Input.base_modules inp modules = Result.ok (r, inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.context = inp.context ∧
    inp'.context_reset = inp.context_reset ∧
    inp'.generations = inp.generations ∧ inp'.root = inp.root ∧
    inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
    inp'.views.minted = inp.views.minted ∧ inp'.views.copies = inp.views.copies ∧
    inp'.views.partial_definitions = inp.views.partial_definitions ∧
    inp'.views.owner = inp.views.owner ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
    inp'.pending_batch = inp.pending_batch ∧ inp'.stores = inp.stores ∧
    inp'.checks = inp.checks ∧ inp'.jobs = inp.jobs ∧
    (M4InputCoupled inp T → M4InputCoupled inp' T) ∧
    (M1InputCoupled inp T.base → M1InputCoupled inp' T.base) ∧
    (∀ {hE : EnvWF T.base.E},
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  obtain ⟨ht, hev, hctx, hcr, hgen, hroot, hcur, hloc, hmint, hcop, hcopOf, hpdef, how,
    htx, htf, hpend, hpb, hst, hchk, hjb, hModMono, hIncMono, hIncMonoF, hTotStep, hFpPres⟩ :=
    base_modules_core (T := T) h
  have hVisB : ∀ n b, parse.views.ModuleViews.visible inp.views n = Result.ok b →
      parse.views.ModuleViews.visible inp'.views n = Result.ok b := fun n b hv => by
    unfold parse.views.ModuleViews.visible at hv ⊢
    rw [hcur]
    cases hc : inp.views.current with
    | none => simp [hc] at hv ⊢; exact hv
    | some cur =>
      simp only [hc] at hv ⊢
      rw [how]
      obtain ⟨o, ho, hv⟩ := bind_eq_ok hv
      rw [ho, bind_ok]
      cases o with
      | none => exact hv
      | some ow =>
        cases b with
        | true => exact hIncMono cur ow hv
        | false => exact hIncMonoF cur ow hv
  have hVis : ∀ n, ViewVisible inp n → ViewVisible inp' n := fun n hv => hVisB n true hv
  refine ⟨ht, hev, hctx, hcr, hgen, hroot, hcur, hloc, hmint, hcop, hpdef, how,
    htx, htf, hpb, hst, hchk, hjb,
    fun hC => m4_coupled_reframe hC hroot ht hev hctx hgen
      (fun c hc => ⟨hc.1, by rw [hgen]; exact hc.2.1,
        fun h0 => (hc.2.2.1 (by rw [← hcr]; exact h0)).trans hctx.symm,
        fun h0 => let ⟨hsp, hnew⟩ := hc.2.2.2 (by rw [← hcr]; exact h0)
          ⟨fun i t ht => let ⟨o, ho, hso⟩ := hsp i t ht; ⟨o, ho, spelling_step_of_visible hev hloc hVisB t o hso⟩, hnew⟩⟩)
      htf hcur hloc hmint hcop hcopOf hpdef hVis (fun _ _ ho => by rw [how]; exact ho) hTotStep
      (fun _ _ cur ow modIdx _ ho hi hm => ⟨by rw [how]; exact ho, hIncMono cur ow hi, hModMono modIdx ow hm⟩)
      hFpPres hpend hpb hst hchk hjb,
    fun hC1 => by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwC, hvwL,
        htf0, hpb0, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC1
      exact ⟨rows, by rw [ht]; exact hok, by rw [ht]; exact hlw, by rw [ht]; exact hinst,
        by rw [hev]; exact hnt, by rw [ht, hev, hctx]; exact hE,
        by rw [hctx]; exact hlive, by rw [hctx, hgen]; exact hgenLe,
        by rw [hev, hctx]; exact hknOK, by rw [hcur]; exact hvwC, by rw [hloc]; exact hvwL,
        by rw [htf]; exact htf0, by rw [hpb]; exact hpb0,
        fun s hs => by
          rw [hst] at hs
          rcases hStores s hs with hN | ⟨ctx, G, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
          · exact Or.inl hN
          · exact Or.inr ⟨ctx, G, a1, a2, by rw [hgen]; exact a3, by rw [hctx]; exact a4,
              by rw [hjb]; exact a5, by rw [hev]; exact a6, by rw [ht, hev]; exact a7,
              by rw [ht, hev]; exact a8, a9⟩,
        by rw [hchk]; exact hChkInv,
        fun job hj => by
          rw [hjb] at hj
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hJobsInv job hj
          exact ⟨a1, a2, a3, a4, by rw [hgen]; exact a5, by rw [hctx]; exact a6,
            by rw [hev]; exact a7, by rw [ht, hev]; exact a8⟩,
        by rw [hjb]; exact hJobsUniq,
        fun n d hr hu hp => by rw [hjb]; exact hCov n d hr hu hp⟩,
    fun hWA => worldAgreesC_reframe_same hWA ht hev hctx,
    fun _ hj => by rw [hev]; exact hj⟩

/-! #### `parse.views.Input.base_owner` -/

/-- Assigning a base owner ordinal `< views.base` to an unowned name `n` preserves
`declaration_identity` for EVERY name `m` (both `owner = none` and `owner = some o < views.base`
fall through to `Local 0`). -/
private theorem declaration_identity_base_owner_inv {inp : parse.Input} {n o1 : U32}
    {m1 : storage.Map U32 U32}
    (hlt : (UScalar.cast .Usize o1).val < inp.views.base.val)
    (hnone : storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      inp.views.owner n = Result.ok none)
    (hins : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 inp.views.owner n o1 = Result.ok m1)
    {inp' : parse.Input}
    (hd : inp'.env.decls = inp.env.decls)
    (hdr : inp'.views.declaration_rows = inp.views.declaration_rows)
    (how : inp'.views.owner = m1)
    (hba : inp'.views.base = inp.views.base)
    (hid : inp'.views.identities = inp.views.identities)
    (q : U32) :
    parse.views.Input.declaration_identity inp' q = parse.views.Input.declaration_identity inp q := by
  have hget := map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash (B := core.borrow.Borrow.Blanket U32) (f := id)
    core.clone.CloneU32 lawfulEq_U32 (fun _ => rfl) lawfulEq_U32 hins q
  unfold parse.views.Input.declaration_identity env.Environment.impl.decls
  rw [hd, hdr, how, hba, hid, hget]
  by_cases hq : q = n
  · subst hq
    simp only [id, ↓reduceIte, hnone]
    congr 1; funext o
    cases o with
    | some _ => rfl
    | none =>
      have hgeFalse : ¬ ((UScalar.cast .Usize o1) >= inp.views.base) := by
        simp only [ge_iff_le, not_le]
        exact hlt
      simp only [lift, bind_ok, hgeFalse, ↓reduceIte]
  · simp [hq]

private theorem base_owner_core {inp inp' : parse.Input} {n module : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.views.Input.base_owner inp n module = Result.ok (r, inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.context = inp.context ∧
    (inp'.context_reset = false → inp.context_reset = false) ∧
    inp'.generations = inp.generations ∧ inp'.root = inp.root ∧
    inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
    inp'.views.minted = inp.views.minted ∧ inp'.views.copies = inp.views.copies ∧
    inp'.views.copy_of = inp.views.copy_of ∧ inp'.views.modules = inp.views.modules ∧
    inp'.views.closures = inp.views.closures ∧
    inp'.views.partial_definitions = inp.views.partial_definitions ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
    inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch ∧
    inp'.stores = inp.stores ∧ inp'.checks = inp.checks ∧ inp'.jobs = inp.jobs ∧
    inp'.fingerprints = inp.fingerprints ∧
    (∀ q, parse.views.Input.declaration_identity inp' q = parse.views.Input.declaration_identity inp q) ∧
    (∀ q o, mapGetU32 inp.views.owner q = Result.ok (some o) →
      mapGetU32 inp'.views.owner q = Result.ok (some o)) ∧
    ((∀ q, ∃ o, mapGetU32 inp.views.owner q = Result.ok o) →
      ∀ q, ∃ o, mapGetU32 inp'.views.owner q = Result.ok o) ∧
    ((inp.views.current = none ∨ ∀ cur o, inp.views.current = some cur →
        mapGetU32 inp.views.modules module = Result.ok (some o) →
        parse.views.ModuleViews.includes inp.views cur o = Result.ok true) →
      ∀ q, parse.views.ModuleViews.visible inp'.views q = parse.views.ModuleViews.visible inp.views q) := by
  have hRefl : inp' = inp →
      inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.context = inp.context ∧
      (inp'.context_reset = false → inp.context_reset = false) ∧
      inp'.generations = inp.generations ∧ inp'.root = inp.root ∧
      inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
      inp'.views.minted = inp.views.minted ∧ inp'.views.copies = inp.views.copies ∧
      inp'.views.copy_of = inp.views.copy_of ∧ inp'.views.modules = inp.views.modules ∧
      inp'.views.closures = inp.views.closures ∧
      inp'.views.partial_definitions = inp.views.partial_definitions ∧
      inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
      inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch ∧
      inp'.stores = inp.stores ∧ inp'.checks = inp.checks ∧ inp'.jobs = inp.jobs ∧
      inp'.fingerprints = inp.fingerprints ∧
      (∀ q, parse.views.Input.declaration_identity inp' q = parse.views.Input.declaration_identity inp q) ∧
      (∀ q o, mapGetU32 inp.views.owner q = Result.ok (some o) →
        mapGetU32 inp'.views.owner q = Result.ok (some o)) ∧
      ((∀ q, ∃ o, mapGetU32 inp.views.owner q = Result.ok o) →
        ∀ q, ∃ o, mapGetU32 inp'.views.owner q = Result.ok o) ∧
      ((inp.views.current = none ∨ ∀ cur o, inp.views.current = some cur →
          mapGetU32 inp.views.modules module = Result.ok (some o) →
          parse.views.ModuleViews.includes inp.views cur o = Result.ok true) →
        ∀ q, parse.views.ModuleViews.visible inp'.views q = parse.views.ModuleViews.visible inp.views q) := by
    rintro rfl
    exact ⟨rfl, rfl, rfl, id, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ ho => ho, id, fun _ _ => rfl⟩
  unfold parse.views.Input.base_owner at h
  obtain ⟨rdy, _, h⟩ := bind_eq_ok h
  cases rdy with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hRefl rfl
  | Ok _ =>
    obtain ⟨o, hoMod, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hRefl rfl
    | some o1 =>
      simp only [lift, bind_ok] at h
      split at h
      · rename_i hlt
        obtain ⟨o2, ho2, h2⟩ := bind_eq_ok h
        cases o2 with
        | none =>
          obtain ⟨_, _, h2⟩ := bind_eq_ok h2
          obtain ⟨b, _, h2⟩ := bind_eq_ok h2
          cases b with
          | true =>
            obtain ⟨m1, hins, h2⟩ := bind_eq_ok h2
            obtain ⟨s1, hcd, h2⟩ := bind_eq_ok h2
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
            unfold parse.Input.clear_dependencies at hcd
            obtain ⟨dep, _, hcd⟩ := bind_eq_ok hcd
            obtain ⟨dgOw, _, hcd⟩ := bind_eq_ok hcd
            cases Result.ok_injective hcd
            let inp1 : parse.Input :=
              { { { inp with views := { inp.views with owner := m1 } } with
                  dep_graph := { inp.dep_graph with owner := dgOw }, dependencies := dep,
                  string_package := false } with
                context_reset := true }
            have hdi_q : ∀ q, parse.views.Input.declaration_identity inp1 q =
                parse.views.Input.declaration_identity inp q := fun q =>
              declaration_identity_base_owner_inv (inp' := inp1) hlt ho2 hins rfl rfl rfl rfl rfl q
            have hgetM1 : ∀ q, mapGetU32 m1 q = if q = n then Result.ok (some o1) else mapGetU32 inp.views.owner q :=
              fun q => by
                unfold mapGetU32
                have hg := map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32
                  U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
                  U32.Insts.Leap_kernelStorageStableHash (B := core.borrow.Borrow.Blanket U32) (f := id)
                  core.clone.CloneU32 lawfulEq_U32 (fun _ => rfl) lawfulEq_U32 hins q
                simpa using hg
            have hOwKeep : ∀ q o, mapGetU32 inp.views.owner q = Result.ok (some o) →
                mapGetU32 m1 q = Result.ok (some o) := by
              intro q o hqo
              have hqNe : q ≠ n := by
                intro hqn; subst hqn
                have := Result.ok_injective (hqo.symm.trans ho2); cases this
              rw [hgetM1 q]; simp only [hqNe, ↓reduceIte]; exact hqo
            have hVisEq :
                (inp.views.current = none ∨ ∀ cur o, inp.views.current = some cur →
                  mapGetU32 inp.views.modules module = Result.ok (some o) →
                  parse.views.ModuleViews.includes inp.views cur o = Result.ok true) →
                ∀ q, parse.views.ModuleViews.visible { inp.views with owner := m1 } q =
                  parse.views.ModuleViews.visible inp.views q := by
              intro hCv q
              unfold parse.views.ModuleViews.visible
              dsimp only
              cases hcur : inp.views.current with
              | none => rfl
              | some cur =>
                change Std.bind (mapGetU32 m1 q) _ = Std.bind (mapGetU32 inp.views.owner q) _
                rw [hgetM1 q]
                by_cases hqn : q = n
                · subst hqn
                  simp only [↓reduceIte, ho2, bind_ok]
                  rcases hCv with hNone | hInc
                  · rw [hcur] at hNone; cases hNone
                  · exact hInc cur o1 hcur hoMod
                · simp only [hqn, ↓reduceIte]
                  congr 1
            have hOwTot : (∀ q, ∃ o, mapGetU32 inp.views.owner q = Result.ok o) →
                ∀ q, ∃ o, mapGetU32 m1 q = Result.ok o := by
              intro hT q
              rw [hgetM1 q]
              by_cases hqn : q = n
              · exact ⟨some o1, by simp [hqn]⟩
              · simp only [hqn, ↓reduceIte]; exact hT q
            exact ⟨rfl, rfl, rfl, (fun h0 => by cases h0), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdi_q, hOwKeep, hOwTot, hVisEq⟩
          | false =>
            iterate 7 obtain ⟨_, _, h2⟩ := bind_eq_ok h2
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
            exact hRefl rfl
        | some owner =>
          dsimp only at h2
          split at h2
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
            exact hRefl rfl
          · iterate 7 obtain ⟨_, _, h2⟩ := bind_eq_ok h2
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
            exact hRefl rfl
      · iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact hRefl rfl

/-- **Headline Theorem (`parse.views.Input.base_owner` Framing):**
Assigns a base module owner `< views.base`, clears `dependencies`, and sets `context_reset := true`,
leaving `declaration_identity` invariant for EVERY name and preserving `M4InputCoupled` (whenever
outside a view or the assigned base module is visible in the active view), `M1InputCoupled`,
`WorldAgreesC`, and `EnvJournaled`. -/
theorem base_owner_coupled {inp inp' : parse.Input} {n module : U32} {T : M4Target}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.views.Input.base_owner inp n module = Result.ok (r, inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.context = inp.context ∧
    inp'.generations = inp.generations ∧ inp'.root = inp.root ∧
    inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
    inp'.views.minted = inp.views.minted ∧ inp'.views.copies = inp.views.copies ∧
    inp'.views.closures = inp.views.closures ∧
    inp'.views.partial_definitions = inp.views.partial_definitions ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
    inp'.pending_batch = inp.pending_batch ∧ inp'.stores = inp.stores ∧
    inp'.checks = inp.checks ∧ inp'.jobs = inp.jobs ∧ inp'.fingerprints = inp.fingerprints ∧
    (∀ q, parse.views.Input.declaration_identity inp' q = parse.views.Input.declaration_identity inp q) ∧
    ((inp.views.current = none ∨ ∀ cur o, inp.views.current = some cur →
        mapGetU32 inp.views.modules module = Result.ok (some o) →
        parse.views.ModuleViews.includes inp.views cur o = Result.ok true) →
      (inp.context_reset = false → ContextSynced inp) →
      M4InputCoupled inp T → M4InputCoupled inp' T) ∧
    (M1InputCoupled inp T.base → M1InputCoupled inp' T.base) ∧
    (∀ {hE : EnvWF T.base.E},
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  obtain ⟨ht, hev, hctx, hcr, hgen, hroot, hcur, hloc, hmint, hcop, hcopOf, hmod, hclo, hpdef,
    htx, htf, hpend, hpb, hst, hchk, hjb, hfp, hdi, hOwKeep, hOwTot, hVisEq⟩ := base_owner_core h
  have hFpa : FingerprintsAgree inp inp' :=
    ⟨fun _ _ hx => by rw [ht]; exact hx, fun _ _ hx => by rw [ht]; exact hx,
     fun _ _ hx => by rw [hev]; exact hx, fun q d hd => by rw [hdi q]; exact hd⟩
  refine ⟨ht, hev, hctx, hgen, hroot, hcur, hloc, hmint, hcop, hclo, hpdef,
    htx, htf, hpb, hst, hchk, hjb, hfp, hdi,
    fun hCv hSync hC => m4_coupled_reframe hC hroot ht hev hctx hgen
      (fun c hc => ⟨hc.1, by rw [hgen]; exact hc.2.1,
        fun h0 => (hc.2.2.1 (hcr h0)).trans hctx.symm,
        fun _ => by
          have hVisB : ∀ q b, parse.views.ModuleViews.visible inp.views q = Result.ok b →
              parse.views.ModuleViews.visible inp'.views q = Result.ok b :=
            fun q _ hq => (hVisEq hCv q).trans hq
          cases hcr0 : inp.context_reset with
          | true =>
            obtain ⟨hsp, hnew⟩ := hc.2.2.2 hcr0
            exact ⟨fun i t ht => let ⟨o, ho, hso⟩ := hsp i t ht
              ⟨o, ho, spelling_step_of_visible hev hloc hVisB t o hso⟩, hnew⟩
          | false =>
            have hcEq : c = inp.context := hc.2.2.1 hcr0
            subst hcEq
            obtain ⟨hsp, hnew⟩ := hSync hcr0
            exact ⟨fun i t ht => let ⟨o, ho, hso⟩ := hsp i t ht
              ⟨o, ho, spelling_step_of_visible hev hloc hVisB t o hso⟩, hnew⟩⟩)
      htf hcur hloc hmint hcop hcopOf hpdef
      (fun q hv => by unfold ViewVisible at hv ⊢; rw [hVisEq hCv q]; exact hv) hOwKeep
      (fun ⟨t1, t2, t3, t4, t5⟩ => ⟨by rw [hloc]; exact t1, by rw [hev]; exact t2,
        hOwTot t3, fun cur hc => by rw [hclo]; exact t4 cur (hcur.symm.trans hc),
        by rw [hclo]; exact t5⟩)
      (fun orig _ cur ow modIdx _ ho hi hm => ⟨hOwKeep orig.name ow ho, by
        unfold parse.views.ModuleViews.includes at hi ⊢; rw [hclo]; exact hi, by rw [hmod]; exact hm⟩)
      (fun hf => by rw [hfp]; exact hf.mono hFpa) hpend hpb hst hchk hjb,
    fun hC1 => by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwC, hvwL,
        htf0, hpb0, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC1
      exact ⟨rows, by rw [ht]; exact hok, by rw [ht]; exact hlw, by rw [ht]; exact hinst,
        by rw [hev]; exact hnt, by rw [ht, hev, hctx]; exact hE,
        by rw [hctx]; exact hlive, by rw [hctx, hgen]; exact hgenLe,
        by rw [hev, hctx]; exact hknOK, by rw [hcur]; exact hvwC, by rw [hloc]; exact hvwL,
        by rw [htf]; exact htf0, by rw [hpb]; exact hpb0,
        fun s hs => by
          rw [hst] at hs
          rcases hStores s hs with hN | ⟨ctx, G, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
          · exact Or.inl hN
          · exact Or.inr ⟨ctx, G, a1, a2, by rw [hgen]; exact a3, by rw [hctx]; exact a4,
              by rw [hjb]; exact a5, by rw [hev]; exact a6, by rw [ht, hev]; exact a7,
              by rw [ht, hev]; exact a8, a9⟩,
        by rw [hchk]; exact hChkInv,
        fun job hj => by
          rw [hjb] at hj
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hJobsInv job hj
          exact ⟨a1, a2, a3, a4, by rw [hgen]; exact a5, by rw [hctx]; exact a6,
            by rw [hev]; exact a7, by rw [ht, hev]; exact a8⟩,
        by rw [hjb]; exact hJobsUniq,
        fun n d hr hu hp => by rw [hjb]; exact hCov n d hr hu hp⟩,
    fun hWA => worldAgreesC_reframe_same hWA ht hev hctx,
    fun _ hj => by rw [hev]; exact hj⟩

/-! #### Name-interning helper and `display_name` / `declaration_name` framing -/

/-- Helper bundle (plain `Prop` conjunction, no `structure`) summarizing a pure name-interning
evolution from `ev` to `ev'`: declarations unchanged, `NameTablesOK` and `EnvOK` preserved,
`names`/`name_keys` extended, and `EnvJournaled` preserved. -/
def EnvNameInternStep (ev ev' : env.Environment) : Prop :=
  ev'.decls = ev.decls ∧
  NamesGrow ev ev' ∧
  (NameTablesOK ev → NameTablesOK ev' ∧ ArenaExtends ev.names ev'.names ∧ ArenaExtends ev.name_keys ev'.name_keys) ∧
  (∀ t ctx rows, EnvOK t ev ctx rows → EnvOK t ev' ctx rows) ∧
  (∀ snaps, EnvJournaled ev snaps → EnvJournaled ev' snaps)

private theorem envNameInternStep_refl (ev : env.Environment) : EnvNameInternStep ev ev :=
  ⟨rfl, NamesGrow.refl _, fun h => ⟨h, ArenaExtends.refl _, ArenaExtends.refl _⟩, fun _ _ _ h => h, fun _ h => h⟩

private theorem envNameInternStep_trans {a b c : env.Environment}
    (h1 : EnvNameInternStep a b) (h2 : EnvNameInternStep b c) : EnvNameInternStep a c := by
  obtain ⟨d1, ng1, nt1, e1, j1⟩ := h1
  obtain ⟨d2, ng2, nt2, e2, j2⟩ := h2
  exact ⟨d2.trans d1, ng1.trans ng2, fun hnt => by
    obtain ⟨hnt1, xn1, xk1⟩ := nt1 hnt
    obtain ⟨hnt2, xn2, xk2⟩ := nt2 hnt1
    exact ⟨hnt2, xn1.trans xn2, xk1.trans xk2⟩,
    fun t ctx rows hE => e2 t ctx rows (e1 t ctx rows hE),
    fun snaps hj => j2 snaps (j1 snaps hj)⟩

private theorem envNameInternStep_of_str_name {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    EnvNameInternStep ev ev' := by
  obtain ⟨hk, hg, hkeep, hc⟩ := str_name_interns h
  exact ⟨hk.1, hg, fun hnt => by
    obtain ⟨hnt', _, _, xk⟩ := str_name_tables hnt h
    exact ⟨hnt', (hkeep hnt.1).2, xk⟩,
    fun _ _ _ hE => hE.intern hk hg hkeep hc,
    fun _ hj => str_name_journaled hj h⟩

private theorem envNameInternStep_of_num_name {ev ev' : env.Environment} {pre n : U32}
    {num : num_bigint.biguint.BigUint}
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) :
    EnvNameInternStep ev ev' := by
  unfold env.Environment.num_name at h
  have hk := intern_name_kept h
  have hg := intern_name_grow h
  have hkeep := intern_name_keep h
  have hc := intern_name_cells h
  exact ⟨hk.1, hg, fun hnt => by
    obtain ⟨hnt', _, _, xk⟩ := intern_name_tables hnt h
    exact ⟨hnt', (hkeep hnt.1).2, xk⟩,
    fun _ _ _ hE => hE.intern hk hg hkeep hc,
    fun _ hj => num_name_journaled hj (by unfold env.Environment.num_name; exact h)⟩

private theorem env_taken_false_rows_none {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows) {n : U32}
    (htk : env.Environment.taken ev n = Result.ok false) : rows n = none := by
  unfold env.Environment.taken at htk
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at htk
  obtain ⟨b, hb, htk⟩ := bind_eq_ok htk
  cases b with
  | true => simp at htk
  | false =>
    unfold storage.Map.contains_key at hb
    have hm := hE.table.map n
    unfold lookupDeclInMap at hm
    rw [hm, bind_ok] at hb
    cases hr : rows n with
    | none => rfl
    | some d => rw [hr] at hb; simp at hb

/-- Helper: minting a fresh uninstalled `(copy, n)` into `views.minted` and `(n, copy)` into
`views.local` preserves `ViewRoutingCoherent`. -/
private theorem viewRoutingCoherent_mint {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {n copy : U32}
    (hVrc : ViewRoutingCoherent inp rows)
    (hng : NamesGrow inp.env inp'.env)
    (hcurNe : inp.views.current ≠ none)
    (hcur : inp'.views.current = inp.views.current)
    (how : inp'.views.owner = inp.views.owner)
    (hclo : inp'.views.closures = inp.views.closures)
    (hcop : inp'.views.copies = inp.views.copies)
    (hcopOf : inp'.views.copy_of = inp.views.copy_of)
    (hlocNone : mapGetU32 inp.views.«local» n = Result.ok none)
    (hmintNone : mapGetU32 inp.views.minted copy = Result.ok none)
    (hrowNone : rows copy = none)
    (hinsMint : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      inp.views.minted copy n = Result.ok inp'.views.minted)
    (hinsLoc : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      inp.views.«local» n copy = Result.ok inp'.views.«local») :
    ViewRoutingCoherent inp' rows := by
  have hgetM : ∀ q, mapGetU32 inp'.views.minted q =
      if q = copy then Result.ok (some n) else mapGetU32 inp.views.minted q := fun q => by
    unfold mapGetU32
    have hg := map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (B := core.borrow.Borrow.Blanket U32) (f := id)
      core.clone.CloneU32 lawfulEq_U32 (fun _ => rfl) lawfulEq_U32 hinsMint q
    simpa using hg
  have hgetL : ∀ q, mapGetU32 inp'.views.«local» q =
      if q = n then Result.ok (some copy) else mapGetU32 inp.views.«local» q := fun q => by
    unfold mapGetU32
    have hg := map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (B := core.borrow.Borrow.Blanket U32) (f := id)
      core.clone.CloneU32 lawfulEq_U32 (fun _ => rfl) lawfulEq_U32 hinsLoc q
    simpa using hg
  refine ⟨fun h0 => (hcurNe (hcur.symm.trans h0)).elim, fun cur hcur' => ⟨?_, ?_⟩,
    ⟨(map_insert_flat hinsLoc).trans hVrc.2.2.1,
     fun text => by
       rcases hng.2 text with heq | ⟨m, hm, _⟩
       · rw [heq]; exact hVrc.2.2.2.1 text
       · exact ⟨some m, hm⟩,
     by rw [how]; exact hVrc.2.2.2.2.1,
     fun cur hc => by rw [hclo]; exact hVrc.2.2.2.2.2.1 cur (hcur.symm.trans hc),
     by rw [hclo]; exact hVrc.2.2.2.2.2.2⟩⟩
  · have hcur0 : inp.views.current = some cur := hcur.symm.trans hcur'
    intro d c hl
    rw [hgetL d] at hl
    by_cases hdn : d = n
    · subst hdn
      simp only [↓reduceIte] at hl
      cases Option.some.inj (Result.ok_injective hl)
      exact .inr (by rw [hgetM copy]; simp only [↓reduceIte])
    · simp only [hdn, ↓reduceIte] at hl
      rcases (hVrc.2.1 cur hcur0).1 d c hl with ⟨hne, hv, copies, hcp, hmem⟩ | hm
      · refine .inl ⟨hne, ?_, copies, by rw [hcop]; exact hcp, hmem⟩
        unfold ViewVisible parse.views.ModuleViews.visible parse.views.ModuleViews.includes at hv ⊢
        rw [hcur, how, hclo]; exact hv
      · have hcNe : c ≠ copy := by
          intro hcc; subst hcc
          have := Result.ok_injective (hm.symm.trans hmintNone); cases this
        exact .inr (by rw [hgetM c]; simp only [hcNe, ↓reduceIte]; exact hm)
  · have hcur0 : inp.views.current = some cur := hcur.symm.trans hcur'
    intro c d hm
    rw [hgetM c] at hm
    by_cases hcc : c = copy
    · subst hcc
      simp only [↓reduceIte] at hm
      cases Option.some.inj (Result.ok_injective hm)
      exact ⟨by rw [hgetL n]; simp only [↓reduceIte], .inl hrowNone⟩
    · simp only [hcc, ↓reduceIte] at hm
      obtain ⟨hl, hstM⟩ := (hVrc.2.1 cur hcur0).2 c d hm
      have hdNe : d ≠ n := by
        intro hdn; subst hdn
        have := Result.ok_injective (hl.symm.trans hlocNone); cases this
      refine ⟨by rw [hgetL d]; simp only [hdNe, ↓reduceIte]; exact hl, ?_⟩
      rcases hstM with hr | ⟨hne, how0, hco0, copies, hcp, hcm⟩
      · exact .inl hr
      · exact .inr ⟨hne, by rw [how]; exact how0, by rw [hcopOf]; exact hco0, copies, by rw [hcop]; exact hcp, hcm⟩

/-- Lift `M4InputCoupled` unconditionally across a pure name-interning step (preserving or minting
into `views.local`); also lifts `WorldAgreesC` separately under `hAuthEq` when `context_reset = false`. -/
private theorem m4_coupled_of_name_intern {inp inp' : parse.Input} {T : M4Target}
    (hC : M4InputCoupled inp T)
    (hStep : EnvNameInternStep inp.env inp'.env)
    (hroot : inp'.root = inp.root) (ht : inp'.t = inp.t)
    (hctx : inp'.context = inp.context) (hcr : inp'.context_reset = inp.context_reset)
    (hgen : inp'.generations = inp.generations) (htf : inp'.transaction_failed = inp.transaction_failed)
    (hcur : inp'.views.current = inp.views.current)
    (hpdef : inp'.views.partial_definitions = inp.views.partial_definitions)
    (hVrcStep : ∀ rows ctx, EnvOK inp.t inp.env ctx rows →
      ViewRoutingCoherent inp rows → ViewRoutingCoherent inp' rows)
    (hdr : inp'.views.declaration_rows = inp.views.declaration_rows)
    (how : inp'.views.owner = inp.views.owner)
    (hclo : inp'.views.closures = inp.views.closures)
    (hmod : inp'.views.modules = inp.views.modules)
    (hcop : inp'.views.copies = inp.views.copies)
    (hba : inp'.views.base = inp.views.base)
    (hid : inp'.views.identities = inp.views.identities)
    (hpend : inp'.pending = inp.pending)
    (hpb : inp'.pending_batch = inp.pending_batch)
    (hst : inp'.stores = inp.stores) (hchk : inp'.checks = inp.checks)
    (hjb : inp'.jobs = inp.jobs) (hfp : inp'.fingerprints = inp.fingerprints) :
    M4InputCoupled inp' T ∧
    (∀ {hE₀ : EnvWF T.base.E},
      inp.context_reset = false →
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      (∀ m, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized m =
        (staticWorld inp.t inp.env inp.context inp.context.known).authorized m) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) := by
  obtain ⟨hdEq, hng, hntStep, hEnvStep, _⟩ := hStep
  obtain ⟨rows, ctx, hrt, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp0,
    hPb0, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
  obtain ⟨hnt', hxNm, hxKeys⟩ := hntStep hnt
  have hE1 : EnvOK inp'.t inp'.env ctx rows := by
    rw [ht]; exact hEnvStep inp.t ctx rows hE
  have hVrc' : ViewRoutingCoherent inp' rows := hVrcStep rows ctx hE hVrc
  have hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes := by rw [ht]; exact ArenaExtends.refl _
  have hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels := by rw [ht]; exact ArenaExtends.refl _
  have hknOK' : KnownOK inp'.env ctx ctx.known := fun slot text hsm => by
    rw [resolve_dead inp.env inp'.env ctx text hEff.1]
    exact hknOK slot text hsm
  have hEffPair : ∃ ctx', EffectiveCtx inp' ctx' ∧ EnvOK inp'.t inp'.env ctx' rows ∧
      KnownOK inp'.env ctx' ctx'.known := by
    cases hcr0 : inp.context_reset with
    | false =>
      exact ⟨ctx, ⟨hEff.1, by rw [hgen]; exact hEff.2.1,
        fun _ => (hEff.2.2.1 hcr0).trans hctx.symm,
        fun h => by rw [hcr, hcr0] at h; cases h⟩, hE1, hknOK'⟩
    | true =>
      exact exists_effectiveCtx_of_mapsTotal (hcr.trans hcr0) hnt' hE1 hVrc'.2.2
  obtain ⟨ctx', hEff', hE1', hknOK''⟩ := hEffPair
  have hStores' : inp'.transaction_failed = false → ∀ s ∈ inp'.stores.val, StorePoolEntryOK inp' rows s := by
    intro htf' s hs
    rw [hst] at hs
    rcases hStores (htf.symm.trans htf') s hs with hNone | ⟨ctx', G, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
    · exact Or.inl hNone
    · have hcE' : EnvOK inp'.t inp'.env ctx' rows := by
        rw [ht]; exact hEnvStep inp.t ctx' rows a7
      have hIdxMono : ∀ (n : U32) (s : Str),
          (do
            let a ← env.Environment.impl.names inp.env
            let i ← lift (UScalar.cast .Usize n)
            let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
            Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s →
          (do
            let a ← env.Environment.impl.names inp'.env
            let i ← lift (UScalar.cast .Usize n)
            let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i
            Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s := by
        intro n s h0
        simp only [env.Environment.impl.names, lift, bind_ok] at h0 ⊢
        obtain ⟨a1, ha1, h0⟩ := bind_eq_ok h0
        cases Result.ok_injective h0
        unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get at ha1 ⊢
        have hg0 : verified_arena.Arena.try_get inp.env.names (UScalar.cast .Usize n) =
            Result.ok (arenaCell inp.env.names (UScalar.cast .Usize n).val) := by
          rw [arena_try_get_eq_append _ a7.namesWF, arenaCell_eq_append a7.namesWF]
        have hg1 : verified_arena.Arena.try_get inp'.env.names (UScalar.cast .Usize n) =
            Result.ok (arenaCell inp'.env.names (UScalar.cast .Usize n).val) := by
          rw [arena_try_get_eq_append _ hcE'.namesWF, arenaCell_eq_append hcE'.namesWF]
        unfold verified_arena.Arena.try_get at hg0 hg1
        simp only [lift, alloc.sync.Arc.deref, bind_ok] at hg0 hg1 ha1 ⊢
        rw [hg0] at ha1; rw [hg1]
        simp only [bind_ok, core.option.Option.expect, ofOption] at ha1 ⊢
        cases hc : arenaCell inp.env.names (UScalar.cast .Usize n).val with
        | none => rw [hc] at ha1; simp at ha1
        | some v =>
          rw [hc] at ha1
          cases Result.ok_injective ha1
          rw [hxNm _ _ hc]
          simp only [bind_ok]
      have hDeclSide : ∀ (ev : env.Environment) (hr : EnvRows ev rows) (n : U32) (d : env.Decl),
          (do
            let r ← env.Environment.get ev n
            match r with
            | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
            | core.result.Result.Err e => do
              let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
              Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (.Ok d) ↔
          rows n = some d := by
        intro ev hr n d
        constructor
        · intro h
          obtain ⟨r, hget, h⟩ := bind_eq_ok h
          cases r with
          | Ok v =>
            cases core.result.Result.Ok.inj (Result.ok_injective h)
            exact (env_get_rows hr n d).mp hget
          | Err _ =>
            obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
        · intro hrn; rw [(env_get_rows hr n d).mpr hrn, bind_ok]
      have hWE : WorldExtends (staticWorld inp.t inp.env ctx' ctx'.known)
          (staticWorld inp'.t inp'.env ctx' ctx'.known) := by
        refine ⟨(fun e n h => by rw [ht]; exact h),
          (fun l u h => by rw [ht]; exact h),
          (fun l u h => by rw [ht]; exact h),
          (fun n d h => by
            dsimp only [staticWorld] at h ⊢
            split at h
            · rename_i hex0
              have hr0 : rows n = some hex0.choose :=
                (hDeclSide inp.env a7.table n _).mp hex0.choose_spec
              split
              · rename_i hex1
                have hch : hex1.choose = hex0.choose :=
                  Option.some.inj (((hDeclSide inp'.env hcE'.table n _).mp hex1.choose_spec).symm.trans hr0)
                rw [hch]; exact h
              · rename_i hneg
                exact (hneg ⟨hex0.choose, (hDeclSide inp'.env hcE'.table n _).mpr hr0⟩).elim
            · cases h),
          rfl,
          (fun n op h => by
            dsimp only [staticWorld] at h ⊢
            split at h
            · rename_i h0
              cases Option.some.inj h
              obtain ⟨s, hs, hnat⟩ := h0.choose_spec
              split
              · rename_i h1
                obtain ⟨s1, hs1, hnat1⟩ := h1.choose_spec
                have hsq : s1 = s := Result.ok_injective (hs1.symm.trans (hIdxMono n s hs))
                subst hsq
                exact congrArg some (Option.some.inj (Result.ok_injective (hnat1.symm.trans hnat)))
              · rename_i hneg
                exact (hneg ⟨h0.choose, s, hIdxMono n s hs, hnat⟩).elim
            · cases h),
          (fun n ⟨⟨op, s, hs, hnat⟩, hnm⟩ =>
            ⟨⟨op, s, hIdxMono n s hs, hnat⟩,
             NativeMatch.mono hxN hxL (IndexExtends.of_extends hxKeys)
               (IndexExtends.of_extends hxNm)
               (fun text m' hr => (resolve_dead inp.env inp'.env ctx' text a2).trans hr)
               (fun m' d hd => by rw [hdEq]; exact hd) hnm⟩)⟩
      refine Or.inr ⟨ctx', G, a1, a2, by rw [hgen]; exact a3, by rw [hctx]; exact a4,
        by rw [hjb]; exact a5,
        fun slot text hsm => by rw [resolve_dead inp.env inp'.env ctx' text a2]; exact a6 slot text hsm,
        hcE',
        StoreInv.env_congr_rows (StoreInv.mono_world hWE a8) a7 hcE',
        a9⟩
  have hFpa : FingerprintsAgree inp inp' :=
    ⟨fun _ _ h => by rw [ht]; exact h,
     fun _ _ h => by rw [ht]; exact h,
     fun n k h => by
       unfold env.Environment.name_key at h ⊢
       simp only [lift, bind_ok] at h ⊢
       exact IndexExtends.of_extends hxKeys (UScalar.cast .Usize n) k h,
     fun n d hd => by rw [declaration_identity_congr n hdEq hdr how hba hid]; exact hd⟩
  have hJobMap : ∀ job, JobRowOK inp rows job → JobRowOK inp' rows job := fun job hj0 => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hj0
    exact ⟨a1, a2, a3, a4, by rw [hgen]; exact a5, by rw [hctx]; exact a6,
      fun slot text hsm => by rw [resolve_dead inp.env inp'.env job.context text a4]; exact a7 slot text hsm,
      by rw [ht]; exact hEnvStep inp.t job.context rows a8⟩
  have hM4' : M4InputCoupled inp' T := by
    refine ⟨rows, ctx', hroot.trans hrt, by rw [ht]; exact hok, by rw [ht]; exact hlw,
      by rw [ht]; exact hinst, hnt', hEff',
      by rw [hctx]; exact hlive, by rw [hctx, hgen]; exact hgenLe, hE1', hknOK'',
      ⟨fun h => by rw [hpdef]; exact hPmc.1 (hcur ▸ h),
       by rw [hpdef]; exact hPmc.2.1,
       fun orig hm => by
         rw [hpdef] at hm
         obtain ⟨hp, hrok, ⟨cur, owner, hcur0, how0, hne, hinc, modIdx, disp, hmod0, hdisp⟩, hm'⟩ := hPmc.2.2 orig hm
         refine ⟨hp, hrok.mono hxN (by rw [ht]) hxNm hE.namesWF hE1.namesWF,
           ⟨cur, owner, hcur.trans hcur0, by rw [how]; exact how0, hne,
             by unfold parse.views.ModuleViews.includes at hinc ⊢; rw [hclo]; exact hinc,
             modIdx, disp, by rw [hmod]; exact hmod0, ?_⟩, hm'⟩
         rcases hdisp with rfl | ⟨copies, hcp, hcm⟩
         · exact .inl rfl
         · exact .inr ⟨copies, by rw [hcop]; exact hcp, hcm⟩⟩,
      hVrc', by rw [hfp]; exact hFp0.mono hFpa, ?_, hStores',
      by rw [hchk]; exact hChkInv, fun job hj => by rw [hjb] at hj; exact hJobMap job (hJobsInv job hj),
      by rw [hjb]; exact hJobsUniq, ?_⟩
    · unfold PendingBatchOK at hPb0 ⊢
      rw [hpb, hpend]
      cases hpb0 : inp.pending_batch with
      | none => simp only [hpb0] at hPb0; exact hPb0
      | some batch =>
        simp only [hpb0] at hPb0
        exact ⟨fun j hj => hJobMap j (hPb0.1 j hj), hPb0.2⟩
    · rw [htf]
      by_cases htf0 : inp.transaction_failed = false
      · simp only [htf0, ↓reduceIte] at hCov ⊢
        intro n d hr hu hp; rw [hjb, hpb]; exact hCov n d hr hu hp
      · simp only [htf0] at hCov ⊢
        exact hCov
  refine ⟨hM4', fun {hE₀} hNoReset hWA hAuthEq => ?_⟩
  have hctxC : ctx = inp.context := hEff.2.2.1 hNoReset
  subst hctxC
  have hDeclEq : ∀ m, (staticWorld inp'.t inp'.env inp.context inp.context.known).decl m =
      (staticWorld inp.t inp.env inp.context inp.context.known).decl m := fun m => by
    rw [staticWorld_decl_eq_rows hE1, staticWorld_decl_eq_rows hE]
  have hkm₁ : GenKnownMatch (staticWorld inp'.t inp'.env inp.context inp.context.known) T.base.g := by
    cases hWA.knownMatch; constructor <;> assumption
  have hWBuild := worldAgreesC_of_builder_step (t₁ := inp'.t) (ev₁ := inp'.env) hE hWA rfl rfl hDeclEq
    (by simpa [hctx] using hAuthEq) (staticWorld_natOp_back hE hE1 hxNm) hxN hxL hkm₁
  simpa [M4Target.toLogicalWorld, M1Target.toLogicalWorld, hctx] using hWBuild.1

private theorem display_step :
    ∀ (inp : parse.Input) (n : U32) (res : U32 × parse.Input),
      parse.views.Input.display inp n = Result.ok res →
      res.2 = { inp with env := res.2.env } ∧ EnvNameInternStep inp.env res.2.env := by
  intro inp
  have hgo : ∀ (n : U32) (res : U32 × parse.Input),
      parse.views.Input.display inp n = Result.ok res →
      res.2 = { inp with env := res.2.env } ∧ EnvNameInternStep inp.env res.2.env := by
    partial_induct parse.views.Input.display
    intro loop ih n res h
    dsimp only at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨o1, _, h⟩ := bind_eq_ok h
    cases o1 with
    | some d =>
      cases Result.ok_injective h
      exact ⟨rfl, envNameInternStep_refl _⟩
    | none =>
      obtain ⟨nk, _, h⟩ := bind_eq_ok h
      obtain ⟨nk1, _, h⟩ := bind_eq_ok h
      cases nk1 with
      | Root =>
        cases Result.ok_injective h
        exact ⟨rfl, envNameInternStep_refl _⟩
      | Str pre s =>
        obtain ⟨⟨p, inp1⟩, hrec, h⟩ := bind_eq_ok h
        obtain ⟨heq1, hst1⟩ := ih pre (p, inp1) hrec
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        split at h
        · cases Result.ok_injective h
          exact ⟨heq1, hst1⟩
        · simp only [lift, bind_ok] at h
          obtain ⟨⟨n1, e1⟩, hsn, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          dsimp only at heq1 ⊢
          exact ⟨by rw [heq1], envNameInternStep_trans hst1 (envNameInternStep_of_str_name hsn)⟩
      | Num pre i =>
        obtain ⟨⟨p, inp1⟩, hrec, h⟩ := bind_eq_ok h
        obtain ⟨heq1, hst1⟩ := ih pre (p, inp1) hrec
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        split at h
        · cases Result.ok_injective h
          exact ⟨heq1, hst1⟩
        · obtain ⟨⟨n1, e1⟩, hnn, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          dsimp only at heq1 ⊢
          exact ⟨by rw [heq1], envNameInternStep_trans hst1 (envNameInternStep_of_num_name hnn)⟩
  exact hgo

/-- **Headline Theorem (`parse.views.Input.display_name` Framing):**
Only interns display names in `inp.env` (keeping `env.decls` and every non-`env` field identical),
preserving `M4InputCoupled` unconditionally (no `WorldAgreesC` or `hAuthEq` needed!) and preserving
`WorldAgreesC` under `hAuthEq` when `context_reset = false`. -/
theorem display_name_coupled {inp inp' : parse.Input} {n m : U32} {T : M4Target}
    (h : parse.views.Input.display_name inp n = Result.ok (m, inp')) :
    inp' = { inp with env := inp'.env } ∧
    EnvNameInternStep inp.env inp'.env ∧
    (M4InputCoupled inp T → M4InputCoupled inp' T) ∧
    (∀ {hE₀ : EnvWF T.base.E},
      M4InputCoupled inp T →
      inp.context_reset = false →
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      (∀ k, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized k =
        (staticWorld inp.t inp.env inp.context inp.context.known).authorized k) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) := by
  have hStep : inp' = { inp with env := inp'.env } ∧ EnvNameInternStep inp.env inp'.env := by
    unfold parse.views.Input.display_name at h
    obtain ⟨i, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨i1, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, envNameInternStep_refl _⟩
      · exact display_step inp n (m, inp') h
    · exact display_step inp n (m, inp') h
  obtain ⟨heq, hst⟩ := hStep
  have hLift := fun (hC : M4InputCoupled inp T) =>
    m4_coupled_of_name_intern hC hst (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      (fun _ _ _ hVrc => by
        refine ⟨fun h0 => by rw [heq]; exact hVrc.1 (by rw [heq] at h0; exact h0),
          fun cur hcur => by
            have hcur0 : inp.views.current = some cur := by rw [heq] at hcur; exact hcur
            refine ⟨fun d c hl => ?_, fun c d hm => ?_⟩
            · rw [heq] at hl
              rcases (hVrc.2.1 cur hcur0).1 d c hl with ⟨hcd, hv, copies, hcp, hmem⟩ | hm
              · exact .inl ⟨hcd, by unfold ViewVisible at hv ⊢; rw [heq]; exact hv,
                  copies, by rw [heq]; exact hcp, hmem⟩
              · exact .inr (by rw [heq]; exact hm)
            · rw [heq] at hm
              obtain ⟨hl, hstM⟩ := (hVrc.2.1 cur hcur0).2 c d hm
              refine ⟨by rw [heq]; exact hl, ?_⟩
              rcases hstM with hr | ⟨hne, how0, hco0, copies, hcp, hcm⟩
              · exact .inl hr
              · exact .inr ⟨hne, by rw [heq]; exact how0, by rw [heq]; exact hco0,
                  copies, by rw [heq]; exact hcp, hcm⟩,
          ⟨by rw [heq]; exact hVrc.2.2.1,
           fun text => by
             rcases hst.2.1.2 text with heqG | ⟨m0, hm0, _⟩
             · rw [heqG]; exact hVrc.2.2.2.1 text
             · exact ⟨some m0, hm0⟩,
           by rw [heq]; exact hVrc.2.2.2.2.1,
           fun cur hc => by rw [heq]; exact hVrc.2.2.2.2.2.1 cur (by rw [heq] at hc; exact hc),
           by rw [heq]; exact hVrc.2.2.2.2.2.2⟩⟩)
      (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
  exact ⟨heq, hst, fun hC => (hLift hC).1, fun hC hNoReset hWA hAuth => (hLift hC).2 hNoReset hWA hAuth⟩

private theorem relocate_minted_prefix_step {inp : parse.Input} :
    ∀ (n : U32) (res : Option U32 × parse.Input),
      parse.views.Input.relocate_minted_prefix inp n = Result.ok res →
      res.2 = { inp with env := res.2.env } ∧ EnvNameInternStep inp.env res.2.env := by
  partial_induct parse.views.Input.relocate_minted_prefix
  intro loop ih n res h
  dsimp only at h
  obtain ⟨nk, _, h⟩ := bind_eq_ok h
  obtain ⟨nk1, _, h⟩ := bind_eq_ok h
  cases nk1 with
  | Root =>
    cases Result.ok_injective h
    exact ⟨rfl, envNameInternStep_refl _⟩
  | Str pre s =>
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1_spec :
        (s1 = Sum.inl () → True) ∧
        (∀ r1 inp1, s1 = Sum.inr (r1, inp1) →
          inp1 = { inp with env := inp1.env } ∧ EnvNameInternStep inp.env inp1.env) := by
      cases o with
      | none =>
        cases Result.ok_injective hs1
        exact ⟨fun _ => trivial, fun _ _ he => by cases he⟩
      | some copy =>
        obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
        cases b with
        | false =>
          cases Result.ok_injective hs1
          exact ⟨fun _ => trivial, fun _ _ he => by cases he⟩
        | true =>
          simp only [lift, bind_ok] at hs1
          obtain ⟨⟨i, e⟩, hsn, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          exact ⟨(fun he => by cases he), fun _ _ he => by
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
            exact ⟨rfl, envNameInternStep_of_str_name hsn⟩⟩
    cases s1 with
    | inr p =>
      have hp := hs1_spec.2 p.1 p.2 rfl
      cases Result.ok_injective h
      exact hp
    | inl _ =>
      obtain ⟨⟨o1, inp1⟩, hrec, h⟩ := bind_eq_ok h
      obtain ⟨heq1, hst1⟩ := ih pre (o1, inp1) hrec
      cases o1 with
      | none =>
        cases Result.ok_injective h
        exact ⟨heq1, hst1⟩
      | some val =>
        simp only [lift, bind_ok] at h
        obtain ⟨⟨i, e⟩, hsn, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        dsimp only at heq1 ⊢
        exact ⟨by rw [heq1], envNameInternStep_trans hst1 (envNameInternStep_of_str_name hsn)⟩
  | Num pre i =>
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1_spec :
        (∀ r1 inp1, s1 = Sum.inr (r1, inp1) →
          inp1 = { inp with env := inp1.env } ∧ EnvNameInternStep inp.env inp1.env) := by
      cases o with
      | none =>
        cases Result.ok_injective hs1
        exact fun _ _ he => by cases he
      | some copy =>
        obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
        cases b with
        | false =>
          cases Result.ok_injective hs1
          exact fun _ _ he => by cases he
        | true =>
          obtain ⟨⟨i1, e⟩, hnn, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          exact fun _ _ he => by
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
            exact ⟨rfl, envNameInternStep_of_num_name hnn⟩
    cases s1 with
    | inr p =>
      have hp := hs1_spec p.1 p.2 rfl
      cases Result.ok_injective h
      exact hp
    | inl _ =>
      obtain ⟨⟨o1, inp1⟩, hrec, h⟩ := bind_eq_ok h
      obtain ⟨heq1, hst1⟩ := ih pre (o1, inp1) hrec
      cases o1 with
      | none =>
        cases Result.ok_injective h
        exact ⟨heq1, hst1⟩
      | some val =>
        obtain ⟨⟨i1, e⟩, hnn, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        dsimp only at heq1 ⊢
        exact ⟨by rw [heq1], envNameInternStep_trans hst1 (envNameInternStep_of_num_name hnn)⟩

private theorem minted_prefix_step {inp inp' : parse.Input} {n : U32} {o : Option U32}
    (h : parse.views.Input.minted_prefix inp n = Result.ok (o, inp')) :
    inp' = { inp with env := inp'.env } ∧ EnvNameInternStep inp.env inp'.env := by
  unfold parse.views.Input.minted_prefix at h
  obtain ⟨len, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, envNameInternStep_refl _⟩
  · exact relocate_minted_prefix_step n (o, inp') h

private theorem view_declaration_name_loop_step {marker : U32} :
    ∀ (inp : parse.Input) (k : U32) (res : parse.Input × U32),
      parse.views.Input.view_declaration_name_loop inp marker k = Result.ok res →
      res.1 = { inp with env := res.1.env } ∧ EnvNameInternStep inp.env res.1.env ∧
      env.Environment.taken res.1.env res.2 = Result.ok false ∧
      mapGetU32 inp.views.minted res.2 = Result.ok none := by
  partial_induct parse.views.Input.view_declaration_name_loop
  intro loop ih inp k res h
  dsimp only at h
  obtain ⟨bu, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨copy, e⟩, hnn, h⟩ := bind_eq_ok h
  have hst := envNameInternStep_of_num_name hnn
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hs_spec :
      (∀ mv, s = Sum.inl mv → mv = inp.views) ∧
      (∀ i1 c1, s = Sum.inr (i1, c1) →
        i1 = { inp with env := e } ∧ c1 = copy ∧
        env.Environment.taken e copy = Result.ok false ∧
        mapGetU32 inp.views.minted copy = Result.ok none) := by
    cases b with
    | true =>
      cases Result.ok_injective hs
      exact ⟨fun _ he => (Sum.inl.inj he).symm, fun _ _ he => by cases he⟩
    | false =>
      obtain ⟨b1, hb1, hs⟩ := bind_eq_ok hs
      cases b1 with
      | true =>
        cases Result.ok_injective hs
        exact ⟨fun _ he => (Sum.inl.inj he).symm, fun _ _ he => by cases he⟩
      | false =>
        cases Result.ok_injective hs
        have hmn : mapGetU32 inp.views.minted copy = Result.ok none := by
          unfold storage.Map.contains_key at hb1
          unfold mapGetU32
          obtain ⟨o, ho, hb1⟩ := bind_eq_ok hb1
          cases o with
          | none => exact ho
          | some _ => cases Result.ok_injective hb1
        exact ⟨(fun _ he => by cases he), fun _ _ he => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
          exact ⟨rfl, rfl, hb, hmn⟩⟩
  cases s with
  | inr p =>
    obtain ⟨hp1, hp2, htk, hmn⟩ := hs_spec.2 p.1 p.2 rfl
    cases Result.ok_injective h
    exact ⟨by rw [hp1], by rw [hp1]; exact hst, by rw [hp1, hp2]; exact htk, by rw [hp2]; exact hmn⟩
  | inl mv =>
    have hmv := hs_spec.1 mv rfl
    subst hmv
    obtain ⟨k1, _, h⟩ := bind_eq_ok h
    obtain ⟨heq1, hst1, htk1, hmn1⟩ := ih { inp with env := e } k1 res h
    exact ⟨by rw [heq1], envNameInternStep_trans hst hst1, htk1, hmn1⟩

/-- **Headline Theorem (`parse.views.Input.view_declaration_name` & `declaration_name` Framing):**
Only interns fresh copy names in `inp.env` and (when `views.current.isSome`) inserts a fresh
uninstalled copy reservation into `views.{local, minted}` and bumps `views.generation`. Preserves
the strengthened active-view `ViewRoutingCoherent`, `PartialMaskCoherent`, `FingerprintsValidFor`,
`EnvJournaled`, and `M4InputCoupled` unconditionally (both inside and outside a module view!),
and preserves `WorldAgreesC` under `hAuthEq` when `context_reset = false`. -/
theorem view_declaration_name_coupled {inp inp' : parse.Input} {n m : U32} {protect : Bool}
    {T : M4Target}
    (h : parse.views.Input.view_declaration_name inp n protect = Result.ok (m, inp')) :
    inp' = { inp with env := inp'.env, views := inp'.views } ∧
    EnvNameInternStep inp.env inp'.env ∧
    inp'.views.current = inp.views.current ∧
    inp'.views.partial_definitions = inp.views.partial_definitions ∧
    inp'.views.owner = inp.views.owner ∧
    inp'.views.closures = inp.views.closures ∧
    inp'.views.copies = inp.views.copies ∧
    inp'.views.base = inp.views.base ∧
    inp'.views.declaration_rows = inp.views.declaration_rows ∧
    inp'.views.identities = inp.views.identities ∧
    (inp.views.current = none → inp' = inp ∧ m = n) ∧
    (M4InputCoupled inp T → M4InputCoupled inp' T) ∧
    (∀ {hE₀ : EnvWF T.base.E},
      M4InputCoupled inp T →
      inp.context_reset = false →
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      (∀ k, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized k =
        (staticWorld inp.t inp.env inp.context inp.context.known).authorized k) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) := by
  have hStep :
      inp' = { inp with env := inp'.env, views := inp'.views } ∧
      EnvNameInternStep inp.env inp'.env ∧
      inp'.views.current = inp.views.current ∧
      inp'.views.partial_definitions = inp.views.partial_definitions ∧
      inp'.views.owner = inp.views.owner ∧
      inp'.views.closures = inp.views.closures ∧
      inp'.views.modules = inp.views.modules ∧
      inp'.views.copies = inp.views.copies ∧
      inp'.views.copy_of = inp.views.copy_of ∧
      inp'.views.base = inp.views.base ∧
      inp'.views.declaration_rows = inp.views.declaration_rows ∧
      inp'.views.identities = inp.views.identities ∧
      (inp.views.current = none → inp' = inp ∧ m = n) ∧
      (inp'.views = inp.views ∨
        (inp.views.current ≠ none ∧
         mapGetU32 inp.views.«local» n = Result.ok none ∧
         mapGetU32 inp.views.minted m = Result.ok none ∧
         env.Environment.taken inp'.env m = Result.ok false ∧
         storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
           U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
           inp.views.minted m n = Result.ok inp'.views.minted ∧
         storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
           U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
           inp.views.«local» n m = Result.ok inp'.views.«local»)) := by
    unfold parse.views.Input.view_declaration_name at h
    dsimp only at h
    split at h
    · rename_i hnone
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, envNameInternStep_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ => ⟨rfl, rfl⟩, Or.inl rfl⟩
    · rename_i hnotnone
      have hcurNe : inp.views.current ≠ none := by
        intro hc; rw [hc] at hnotnone; exact hnotnone rfl
      obtain ⟨o, hlocO, h⟩ := bind_eq_ok h
      cases o with
      | some c =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, envNameInternStep_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun hc => (hcurNe hc).elim, Or.inl rfl⟩
      | none =>
        obtain ⟨b1, _, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        have hs_spec : ∀ r1 inp1, s = Sum.inr (r1, inp1) → inp1 = inp := by
          cases b1 with
          | false => cases Result.ok_injective hs; exact fun _ _ he => by cases he
          | true =>
            obtain ⟨b2, _, hs⟩ := bind_eq_ok hs
            cases b2 with
            | false => cases Result.ok_injective hs; exact fun _ _ he => by cases he
            | true =>
              cases Result.ok_injective hs
              exact fun _ _ he => (Prod.mk.inj (Sum.inr.inj he)).2.symm
        cases s with
        | inr p =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          rw [hs_spec p.1 p.2 rfl]
          exact ⟨rfl, envNameInternStep_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            fun hc => (hcurNe hc).elim, Or.inl rfl⟩
        | inl _ =>
          obtain ⟨b2, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨self1, rel⟩, hrel, h⟩ := bind_eq_ok h
          have h1 : self1 = { inp with env := self1.env } ∧ EnvNameInternStep inp.env self1.env := by
            cases b2 with
            | true =>
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hrel)
              exact ⟨rfl, envNameInternStep_refl _⟩
            | false =>
              obtain ⟨⟨rel1, self2⟩, hmp, hrel⟩ := bind_eq_ok hrel
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hrel)
              exact minted_prefix_step hmp
          obtain ⟨heq1, hst1⟩ := h1
          obtain ⟨⟨self2, exact⟩, hex, h⟩ := bind_eq_ok h
          have h2 : self2 = self1 := by
            split at hex
            · obtain ⟨b4, _, hex⟩ := bind_eq_ok hex
              cases b4 with
              | true => exact (Prod.mk.inj (Result.ok_injective hex)).1.symm
              | false =>
                obtain ⟨_, _, hex⟩ := bind_eq_ok hex
                exact (Prod.mk.inj (Result.ok_injective hex)).1.symm
            · exact (Prod.mk.inj (Result.ok_injective hex)).1.symm
          subst self2
          cases exact with
          | true =>
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨by rw [heq1], hst1, by rw [heq1], by rw [heq1], by rw [heq1],
              by rw [heq1], by rw [heq1], by rw [heq1], by rw [heq1], by rw [heq1],
              by rw [heq1], by rw [heq1],
              fun hc => (hcurNe hc).elim, Or.inl (by rw [heq1])⟩
          | false =>
            obtain ⟨s1, hs1, h1⟩ := bind_eq_ok h
            have hs1_spec :
                (∀ i3 rel3, s1 = Sum.inl (i3, rel3) → i3 = self1) ∧
                (∀ c3 i3, s1 = Sum.inr (c3, i3) →
                  i3 = { self1 with views := i3.views } ∧
                  i3.views.current = self1.views.current ∧
                  i3.views.partial_definitions = self1.views.partial_definitions ∧
                  i3.views.owner = self1.views.owner ∧
                  i3.views.closures = self1.views.closures ∧
                  i3.views.modules = self1.views.modules ∧
                  i3.views.copies = self1.views.copies ∧
                  i3.views.copy_of = self1.views.copy_of ∧
                  i3.views.base = self1.views.base ∧
                  i3.views.declaration_rows = self1.views.declaration_rows ∧
                  i3.views.identities = self1.views.identities ∧
                  mapGetU32 self1.views.minted c3 = Result.ok none ∧
                  env.Environment.taken self1.env c3 = Result.ok false ∧
                  storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
                    U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
                    self1.views.minted c3 n = Result.ok i3.views.minted ∧
                  storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
                    U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
                    self1.views.«local» n c3 = Result.ok i3.views.«local») := by
              cases rel with
              | none =>
                cases Result.ok_injective hs1
                exact ⟨fun _ _ he => (Prod.mk.inj (Sum.inl.inj he)).1.symm, fun _ _ he => by cases he⟩
              | some cand =>
                obtain ⟨b4, hb4, hs1⟩ := bind_eq_ok hs1
                obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
                have hs2_spec :
                    (∀ mv, s2 = Sum.inl mv → mv = self1.views) ∧
                    (∀ c3 i3, s2 = Sum.inr (c3, i3) →
                      i3 = { self1 with views := i3.views } ∧
                      i3.views.current = self1.views.current ∧
                      i3.views.partial_definitions = self1.views.partial_definitions ∧
                      i3.views.owner = self1.views.owner ∧
                      i3.views.closures = self1.views.closures ∧
                      i3.views.modules = self1.views.modules ∧
                      i3.views.copies = self1.views.copies ∧
                      i3.views.copy_of = self1.views.copy_of ∧
                      i3.views.base = self1.views.base ∧
                      i3.views.declaration_rows = self1.views.declaration_rows ∧
                      i3.views.identities = self1.views.identities ∧
                      mapGetU32 self1.views.minted c3 = Result.ok none ∧
                      env.Environment.taken self1.env c3 = Result.ok false ∧
                      storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
                        U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
                        self1.views.minted c3 n = Result.ok i3.views.minted ∧
                      storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
                        U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
                        self1.views.«local» n c3 = Result.ok i3.views.«local») := by
                  cases b4 with
                  | true =>
                    cases Result.ok_injective hs2
                    exact ⟨fun _ he => (Sum.inl.inj he).symm, fun _ _ he => by cases he⟩
                  | false =>
                    obtain ⟨b5, hb5, hs2⟩ := bind_eq_ok hs2
                    cases b5 with
                    | true =>
                      cases Result.ok_injective hs2
                      exact ⟨fun _ he => (Sum.inl.inj he).symm, fun _ _ he => by cases he⟩
                    | false =>
                      have hmn : mapGetU32 self1.views.minted cand = Result.ok none := by
                        unfold storage.Map.contains_key at hb5
                        unfold mapGetU32
                        obtain ⟨o, ho, hb5⟩ := bind_eq_ok hb5
                        cases o with
                        | none => exact ho
                        | some _ => cases Result.ok_injective hb5
                      obtain ⟨mMint, hinsMint, hs2⟩ := bind_eq_ok hs2
                      obtain ⟨mLoc, hinsLoc, hs2⟩ := bind_eq_ok hs2
                      obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                      cases Result.ok_injective hs2
                      exact ⟨(fun _ he => by cases he), fun _ _ he => by
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
                        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmn, hb4, hinsMint, hinsLoc⟩⟩
                cases s2 with
                | inl mv =>
                  cases Result.ok_injective hs1
                  have hmv := hs2_spec.1 mv rfl
                  subst hmv
                  exact ⟨fun _ _ he => (Prod.mk.inj (Sum.inl.inj he)).1.symm, fun _ _ he => by cases he⟩
                | inr p2 =>
                  have hp2 := hs2_spec.2 p2.1 p2.2 rfl
                  cases Result.ok_injective hs1
                  exact ⟨(fun _ _ he => by cases he), fun _ _ he => by
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
                    exact hp2⟩
            cases s1 with
            | inr p1 =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
              obtain ⟨heq2, v1, v2, v3, v4, vMod, v5, vCopOf, v6, v7, v8, hmn, htk, hinsM, hinsL⟩ :=
                hs1_spec.2 p1.1 p1.2 rfl
              exact ⟨by rw [heq2, heq1], by rw [heq2]; exact hst1,
                v1.trans (by rw [heq1]), v2.trans (by rw [heq1]), v3.trans (by rw [heq1]),
                v4.trans (by rw [heq1]), vMod.trans (by rw [heq1]), v5.trans (by rw [heq1]),
                vCopOf.trans (by rw [heq1]), v6.trans (by rw [heq1]), v7.trans (by rw [heq1]),
                v8.trans (by rw [heq1]),
                fun hc => (hcurNe hc).elim,
                Or.inr ⟨hcurNe, hlocO, by rw [heq1] at hmn; exact hmn,
                  by rw [heq2]; exact htk, by rw [heq1] at hinsM; exact hinsM,
                  by rw [heq1] at hinsL; exact hinsL⟩⟩
            | inl p1 =>
              rcases p1 with ⟨self1', rel'⟩
              have hi3 := hs1_spec.1 self1' rel' rfl
              subst self1'
              simp only [lift, bind_ok] at h1
              obtain ⟨⟨marker, e2⟩, hsn, h1⟩ := bind_eq_ok h1
              have hst2 := envNameInternStep_trans hst1 (envNameInternStep_of_str_name hsn)
              obtain ⟨⟨inp3, copy⟩, hloop, h1⟩ := bind_eq_ok h1
              obtain ⟨heq3, hst3, htk3, hmn3⟩ :=
                view_declaration_name_loop_step { self1 with env := e2 } 1#u32 (inp3, copy) hloop
              dsimp only at heq3 hst3 htk3 hmn3
              obtain ⟨mMint, hinsM, h1⟩ := bind_eq_ok h1
              obtain ⟨mLoc, hinsL, h1⟩ := bind_eq_ok h1
              obtain ⟨_, _, h1⟩ := bind_eq_ok h1
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
              exact ⟨by rw [heq3, heq1], envNameInternStep_trans hst2 hst3,
                by rw [heq3, heq1], by rw [heq3, heq1], by rw [heq3, heq1],
                by rw [heq3, heq1], by rw [heq3, heq1], by rw [heq3, heq1],
                by rw [heq3, heq1], by rw [heq3, heq1], by rw [heq3, heq1],
                by rw [heq3, heq1],
                fun hc => (hcurNe hc).elim,
                Or.inr ⟨hcurNe, hlocO, by rw [heq1] at hmn3; exact hmn3, htk3,
                  by rw [heq3, heq1] at hinsM; exact hinsM,
                  by rw [heq3, heq1] at hinsL; exact hinsL⟩⟩
  obtain ⟨heq, hst, hcur, hpdef, how, hclo, hmod, hcop, hcopOf, hba, hdr, hid, hnone, hMintOrSame⟩ := hStep
  have hVrcStep : ∀ rows ctx, EnvOK inp.t inp.env ctx rows →
      ViewRoutingCoherent inp rows → ViewRoutingCoherent inp' rows := by
    intro rows ctx hE hVrc
    rcases hMintOrSame with hSame | ⟨hcurNe, hlocNone, hmintNone, htk, hinsM, hinsL⟩
    · refine ⟨fun h0 => by rw [hSame]; exact hVrc.1 (hcur ▸ h0), fun cur hcur' => ?_,
        ⟨by rw [hSame]; exact hVrc.2.2.1,
         fun text => by
           rcases hst.2.1.2 text with heqG | ⟨m0, hm0, _⟩
           · rw [heqG]; exact hVrc.2.2.2.1 text
           · exact ⟨some m0, hm0⟩,
         by rw [hSame]; exact hVrc.2.2.2.2.1,
         fun cur hc => by rw [hSame]; exact hVrc.2.2.2.2.2.1 cur (hcur.symm.trans hc),
         by rw [hSame]; exact hVrc.2.2.2.2.2.2⟩⟩
      have hcur0 : inp.views.current = some cur := hcur.symm.trans hcur'
      refine ⟨fun d c hl => ?_, fun c d hm => ?_⟩
      · rw [hSame] at hl
        rcases (hVrc.2.1 cur hcur0).1 d c hl with ⟨hcd, hv, copies, hcp, hmem⟩ | hm
        · refine .inl ⟨hcd, ?_, copies, by rw [hSame]; exact hcp, hmem⟩
          unfold ViewVisible at hv ⊢; rw [hSame]; exact hv
        · exact .inr (by rw [hSame]; exact hm)
      · rw [hSame] at hm
        obtain ⟨hl, hstM⟩ := (hVrc.2.1 cur hcur0).2 c d hm
        refine ⟨by rw [hSame]; exact hl, ?_⟩
        rcases hstM with hr | ⟨hne, how0, hco0, copies, hcp, hcm⟩
        · exact .inl hr
        · exact .inr ⟨hne, by rw [hSame]; exact how0, by rw [hSame]; exact hco0,
            copies, by rw [hSame]; exact hcp, hcm⟩
    · have hE' : EnvOK inp.t inp'.env ctx rows := hst.2.2.2.1 inp.t ctx rows hE
      exact viewRoutingCoherent_mint hVrc hst.2.1 hcurNe hcur how hclo hcop hcopOf hlocNone hmintNone
        (env_taken_false_rows_none hE' htk) hinsM hinsL
  have hLift := fun (hC : M4InputCoupled inp T) =>
    m4_coupled_of_name_intern hC hst (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      (by rw [heq]) (by rw [heq]) hcur hpdef hVrcStep hdr how hclo hmod hcop hba hid
      (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
  exact ⟨heq, hst, hcur, hpdef, how, hclo, hcop, hba, hdr, hid, hnone,
    fun hC => (hLift hC).1, fun hC hNoReset hWA hAuth => (hLift hC).2 hNoReset hWA hAuth⟩

/-- **Headline Theorem (`parse.views.Input.declaration_name` Framing):**
Delegates directly to `view_declaration_name inp n inp.root` and preserves `M4InputCoupled`
unconditionally (both inside and outside an active view!) and `WorldAgreesC` under `hAuthEq`
when `context_reset = false`. -/
theorem declaration_name_coupled {inp inp' : parse.Input} {n m : U32}
    {T : M4Target}
    (h : parse.views.Input.declaration_name inp n = Result.ok (m, inp')) :
    inp' = { inp with env := inp'.env, views := inp'.views } ∧
    EnvNameInternStep inp.env inp'.env ∧
    (inp.views.current = none → inp' = inp ∧ m = n) ∧
    (M4InputCoupled inp T → M4InputCoupled inp' T) ∧
    (∀ {hE₀ : EnvWF T.base.E},
      M4InputCoupled inp T →
      inp.context_reset = false →
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      (∀ k, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized k =
        (staticWorld inp.t inp.env inp.context inp.context.known).authorized k) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) := by
  unfold parse.views.Input.declaration_name at h
  obtain ⟨h1, h2, _, _, _, _, _, _, _, _, h3, h4, h5⟩ := view_declaration_name_coupled (T := T) h
  exact ⟨h1, h2, h3, h4, h5⟩

#print axioms M4InputCoupled.toM1
#print axioms M4InputCoupled.settled_coverage
#print axioms M4InputCoupled.poisoned_retained_coverage
#print axioms worldAgreesC_view_scoped
#print axioms live_vs_scoped_spelling_agree
#print axioms input_new_root_sound
#print axioms term_counts_spec
#print axioms visible_constant_spec
#print axioms declared_spec
#print axioms release_checking_memory_coupled
#print axioms release_checking_memory_coupled_mapped
#print axioms fingerprint_of_coupled
#print axioms name_native_module_coupled
#print axioms base_modules_coupled
#print axioms base_owner_coupled
#print axioms display_name_coupled
#print axioms view_declaration_name_coupled
#print axioms declaration_name_coupled

end Layered.Check
