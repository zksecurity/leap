import Probe.OutsideSpecs

/-!
# Concrete Witnessed Instances for `InitStore`, All 8 `OutsideHelpers`, and `StepOneContract`

Constructs concrete initial Rust states directly from the extracted functions
(`Terms.new`, `Store.default` / `Store.init`, `Engine.new`), proves their full invariants
(`StoreInv`, `SliceStore`, `SliceEngineWF`), and exhibits concrete `example` witnesses executing
every one of the 8 unproved `OutsideHelpers` contracts — including `sort` at BOTH level `0#u32`
and level `1#u32` (exercising Objection 2's fixed `TableInv` key word order) and `termsNode` on a
real append (exercising Objection 4's `arenaLen nodes = arenaLen meta` and `MetaWF`) — plus
concrete execution witnesses of `StepOneContract` obligations (`eval_leaf`, `whnf`, `sort_level`,
`conv_types`) on `Sort 0`, without assuming `OutsideHelpers` or `StepOneContract`.
-/

open Aeneas Aeneas.Std Leap.EndStatement Leap.Refinement.Levels Leap.Refinement.Terms
open Probe.Mutual Probe.Tactics Probe.DomainTactics

namespace Probe.Witnesses

/-- Minimal reduction laws for the two opaque external Rust axioms (`Arc::get_mut` and
`CancelToken::never`) executed by `Universes::default`, `Terms::new`, `Store::default`, and
`Engine::new` (consistent with `EndStatement.arcCowLaw`). -/
structure WitnessExtLaws : Prop where
  arcGetMut : ∀ {T : Type} (x : T),
    alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (some x, fun o => o.getD x)
  cancelNever : ∃ ct, _root_.limits.CancelToken.never = Result.ok ct

private theorem bind_step {α β : Type} {m : Result α} {a : α} {f : α → Result β} {b : β}
    (hm : m = Result.ok a) (hf : f a = Result.ok b) : (do let x ← m; f x) = Result.ok b := by
  rw [hm, bind_ok]; exact hf

private theorem exists_bind_step {α β : Type} {m : Result α} {a : α} {f : α → Result β} {P : β → Prop}
    (hm : m = Result.ok a) (hf : ∃ b, f a = Result.ok b ∧ P b) :
    ∃ b, (do let x ← m; f x) = Result.ok b ∧ P b := by
  rw [hm, bind_ok]; exact hf

private theorem usize_max_ge_10 : 10 ≤ Usize.max := by scalar_tac

private theorem wp_eq_ok {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ x, m = Result.ok x ∧ P x := by
  cases hm : m with
  | ret x => rw [hm] at h; exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => rw [hm] at h; exact absurd h (by simp [WP.spec_vis])
  | div => rw [hm] at h; exact absurd h (by simp [WP.spec_div])

private theorem usize_mul_eq (a b c : Usize) (h : a.val * b.val = c.val) :
    a * b = Result.ok c := by
  obtain ⟨z, hz, hzVal, _⟩ := wp_eq_ok (UScalar.mul_bv_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  subst this; exact hz

private theorem usize_sub_eq (a b c : Usize) (h : b.val ≤ a.val) (heq : a.val - b.val = c.val) :
    a - b = Result.ok c := by
  obtain ⟨z, hz, hzVal, _⟩ := wp_eq_ok (UScalar.sub_bv_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  subst this; exact hz

private theorem usize_add_eq (a b c : Usize) (heq : a.val + b.val = c.val) :
    a + b = Result.ok c := by
  obtain ⟨z, hz, hzVal, _⟩ := wp_eq_ok (UScalar.add_bv_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  subst this; exact hz

private theorem usize_div_eq (a b c : Usize) (hb : b.val ≠ 0) (heq : a.val / b.val = c.val) :
    a / b = Result.ok c := by
  obtain ⟨z, hz, hzVal⟩ := UScalar.div_spec a (y := b) hb
  have : z = c := UScalar.eq_of_val_eq (by omega)
  subst this; exact hz

private theorem usize_numBits_ge_32 : 32 ≤ UScalarTy.Usize.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]

private theorem usize_min_slots : Kernel.table.MIN_SLOTS = Result.ok 1024#usize := by
  unfold Kernel.table.MIN_SLOTS
  have hnb := usize_numBits_ge_32
  have hlt10 : (10#i32).val < UScalarTy.Usize.numBits := by change (10 : Int) < _; omega
  obtain ⟨z, hz, hzVal, _⟩ := wp_eq_ok (UScalar.ShiftLeft_IScalar_spec (1#usize) (10#i32) (UScalar.size .Usize)
    (by decide) hlt10 rfl)
  have hpow : 1024 < UScalar.size .Usize := by
    have hnb' : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
    have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hnb'
    rw [UScalar.size]; simp only [UScalarTy.numBits]; omega
  have hval : z.val = 1024 := by
    rw [hzVal]; simpa [Nat.shiftLeft_eq] using Nat.mod_eq_of_lt hpow
  have : z = 1024#usize := UScalar.eq_of_val_eq hval
  subst this; exact hz

private theorem try_from_usize_u32 (i : Usize) (u : U32) (h : i.val = u.val) :
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i = Result.ok (.Ok u) := by
  obtain ⟨r, hr, hok, _⟩ := wp_eq_ok (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec i)
  obtain ⟨x, rfl, hx⟩ := hok (by scalar_tac)
  have : x = u := UScalar.eq_of_val_eq (by omega)
  subst this; exact hr

private theorem nbe_id_eq (i : Usize) (u : U32) (h : i.val = u.val) (hlt : u.val < 10) :
    Kernel.nbe.id i = Result.ok u := by
  unfold Kernel.nbe.id
  rw [try_from_usize_u32 i u h, bind_ok]; dsimp only
  have hst : Kernel.nbe.STUCK = Result.ok 4294967294#u32 := by
    unfold Kernel.nbe.STUCK core.num.U32.MAX; rfl
  rw [hst, bind_ok]
  have hltS : u < 4294967294#u32 := by scalar_tac
  simp [massert, hltS]

private def u32bv (x : U32) : BitVec 32 := x.bv
private def u64bv (x : U64) : BitVec 64 := x.bv

private theorem u32_eq_of_bv {a b : U32} (h : u32bv a = u32bv b) : a = b :=
  UScalar.eq_of_val_eq (congrArg BitVec.toNat h)

private theorem cast_usize_u32 (u : U32) (i : Usize) (h : u.val = i.val) :
    (UScalar.cast .Usize u : Usize) = i := by
  apply UScalar.eq_of_val_eq
  have hnb : 32 ≤ UScalarTy.Usize.numBits := usize_numBits_ge_32
  have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) hnb
  have hlt : u.val < 2 ^ 32 := u.hBounds
  simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by change u.val < 2 ^ UScalarTy.Usize.numBits; omega)]
  exact h

private theorem vec_index_eq {T : Type} {v : alloc.vec.Vec T} {idx : Usize} {x : T}
    (hlt : idx.val < v.val.length) (hget : v.val[idx.val]'hlt = x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v idx = Result.ok x := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index Slice.index_usize
  change (match v.val[idx.val]? with | none => Result.fail Error.arrayOutOfBounds | some y => Result.ok y) = Result.ok x
  rw [List.getElem?_eq_getElem hlt, hget]

private theorem vec_index_mut_eq {T : Type} {v : alloc.vec.Vec T} {idx : Usize} {x : T}
    (hlt : idx.val < v.val.length) (hget : v.val[idx.val]'hlt = x) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v idx =
      Result.ok (x, fun y => { slice := v.slice.set idx y }) := by
  unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index_mut
    Slice.index_mut_usize Slice.index_usize
  have h1 : v.slice[idx]? = some x := by
    change (v.slice.val)[idx.val]? = some x
    rw [show v.slice.val = v.val from rfl, List.getElem?_eq_getElem hlt, hget]
  have hbind : ∀ {α β : Type} (a : α) (f : α → Result β), (Bind.bind (Result.ok a) f) = f a := fun _ _ => bind_ok _ _
  have hpure : ∀ {α : Type} (a : α), (pure a : Result α) = Result.ok a := fun _ => rfl
  simp only [h1, hbind, hpure]

private theorem vec_len_eq {T : Type} {v : alloc.vec.Vec T} {n : Usize} (h : v.val.length = n.val) :
    alloc.vec.Vec.len v = n :=
  UScalar.eq_of_val_eq (by change v.val.length = n.val; exact h)

private theorem empty_slice_clone_u32 (h : ([] : List U32).length ≤ Usize.max) :
    Slice.clone (liftFun1 core.clone.impls.CloneU32.clone) (Slice.from [] h) = Result.ok (Slice.from [] h) := by
  obtain ⟨s', hs', hsEq⟩ := wp_eq_ok (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := Slice.from [] h)
    (fun _ _ => by simp [core.clone.CloneU32, core.clone.impls.CloneU32.clone]))
  subst hsEq; exact hs'

private theorem trailingZeros_1024 (w : Nat) (hw : 11 ≤ w) : StdModel.trailingZeros w 1024 = 10 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hw
  simp [StdModel.trailingZeros]

/-! ### 1. Initial Rust `Terms`, `Store`, and `Engine` (`Terms.new`, `Store.default`, `Engine.new`) -/

private def emptyHashMap (K V S : Type) : std.collections.hash.map.HashMap K V S alloc.alloc.Global :=
  ⟨KernelModel.FiniteMap.empty, by simp [KernelModel.FiniteMap.empty]⟩

private def emptyInterner (K V : Type) : Kernel.verified_interner.Interner K V :=
  { base := { flat := none, «local» := emptyHashMap K V Kernel.rustc_hash.FxBuildHasher,
              removed := ⟨emptyHashMap K Unit Kernel.rustc_hash.FxBuildHasher⟩,
              len := 0#usize, undo := none },
    tail := emptyHashMap K V Kernel.rustc_hash.FxBuildHasher, «private» := false, leases := 0#usize }

private theorem hashmap_default_eq (K V : Type) :
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default K V
      Kernel.rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault =
    Result.ok (emptyHashMap K V Kernel.rustc_hash.FxBuildHasher) := by
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
    Kernel.rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default
  simp only [bind_ok]; rfl

private theorem interner_default_eq (K V : Type) :
    Kernel.verified_interner.Interner.Insts.CoreDefaultDefault.default K V =
    Result.ok (emptyInterner K V) := by
  unfold Kernel.verified_interner.Interner.Insts.CoreDefaultDefault.default
    Kernel.storage.Map.Insts.CoreDefaultDefault.default
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default
  simp only [hashmap_default_eq, bind_ok, lift, alloc.sync.Arc.new]; rfl

private theorem interner_get_empty {K V : Type}
    (hH : core.hash.Hash K) (hE : core.cmp.Eq K)
    (hS : Kernel.storage.StableHash K) (hC : core.clone.Clone K) (k : K) :
    Kernel.verified_interner.Interner.get hH hE hS hC (emptyInterner K V) k = Result.ok none := by
  unfold Kernel.verified_interner.Interner.get Kernel.storage.Map.get
    std.collections.hash.map.HashMap.get
  simp [emptyInterner, emptyHashMap, KernelModel.FiniteMap.empty, KernelModel.FiniteMap.search,
    lift, alloc.sync.Arc.deref, core.option.Option.is_none]

private theorem interner_insert_empty {K V : Type}
    (hExt : WitnessExtLaws)
    (hH : core.hash.Hash K) (hE : core.cmp.Eq K)
    (hS : Kernel.storage.StableHash K) (hC : core.clone.Clone K) (k : K) (v : V) :
    ∃ it1 : Kernel.verified_interner.Interner K V,
      Kernel.verified_interner.Interner.insert hH hE hS hC (emptyInterner K V) k v = Result.ok it1 ∧
      it1 = { emptyInterner K V with
              base := { (emptyInterner K V).base with
                «local» := ⟨KernelModel.FiniteMap.empty.put k v, by
                  have := usize_max_ge_10; simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, KernelModel.FiniteMap.empty]; omega⟩ } } := by
  have hle : (KernelModel.FiniteMap.empty.put k v).entries.length ≤ Usize.max := by
    have := usize_max_ge_10; simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, KernelModel.FiniteMap.empty]; omega
  refine ⟨_, ?_, rfl⟩
  have hArc : Kernel.verified_exclusive.arc_exclusive_mut (emptyInterner K V).base =
      Result.ok ((emptyInterner K V).base, fun m => m) := by
    unfold Kernel.verified_exclusive.arc_exclusive_mut core.option.Option.expect0Mut1T0 core.option.Option.unwrapMut0T0
    rw [hExt.arcGetMut, bind_ok]
    refine bind_step (a := ((emptyInterner K V).base, some)) rfl rfl
  have hMapIns : Kernel.storage.Map.insert hH hE hS hC (emptyInterner K V).base k v =
      Result.ok { (emptyInterner K V).base with «local» := ⟨KernelModel.FiniteMap.empty.put k v, hle⟩ } := by
    let hm1 : std.collections.hash.map.HashMap K V Kernel.rustc_hash.FxBuildHasher alloc.alloc.Global :=
      ⟨KernelModel.FiniteMap.empty.put k v, hle⟩
    have hHm : std.collections.hash.map.HashMap.insert hE hH
        Kernel.rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (emptyHashMap K V Kernel.rustc_hash.FxBuildHasher) k v = Result.ok (none, hm1) := by
      unfold std.collections.hash.map.HashMap.insert KernelModel.withContents
      simp only [emptyHashMap]
      refine bind_step (a := none) rfl ?_
      refine bind_step (a := hm1) (by simp only [hle, ↓reduceDIte]; rfl) rfl
    unfold Kernel.storage.Map.insert
    simp only [emptyInterner, core.option.Option.is_none, ↓reduceIte]
    refine bind_step (a := Sum.inr { (emptyInterner K V).base with «local» := hm1 }) (by
      refine bind_step hHm rfl) rfl
  unfold Kernel.verified_interner.Interner.insert std.collections.hash.map.HashMap.is_empty
  simp only [emptyInterner, emptyHashMap,
    show (KernelModel.FiniteMap.empty : KernelModel.FiniteMap K V).entries.isEmpty = true from rfl,
    show (0#usize > 0#usize) = False from by decide, Bool.false_eq_true, ↓reduceIte, bind_ok]
  refine bind_step hArc ?_
  refine bind_step hMapIns rfl

private theorem vec_push_exists {α : Type} (v : alloc.vec.Vec α) (x : α)
    (hlt : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = Result.ok v' ∧ v'.val = v.val ++ [x] := by
  obtain ⟨v', hv', _⟩ := wp_eq_ok (alloc.vec.Vec.push_spec v x hlt)
  exact ⟨v', hv', Leap.Refinement.Models.vec_push_val hv'⟩

private theorem arena_default_wf {α : Type} :
    ∃ a : Kernel.verified_arena.Arena α,
      Kernel.verified_arena.Arena.Insts.CoreDefaultDefault.default α = Result.ok a ∧
      InMemoryArenaWF a ∧ arenaLen a = 0 ∧ ∀ i, arenaCell a i = none := by
  let a : Kernel.verified_arena.Arena α :=
    { base := { values := alloc.vec.Vec.new α, len := 0#usize, flat := none },
      tail := alloc.vec.Vec.new α, «private» := false, leases := 0#usize }
  have hwf : InMemoryArenaWF a := ⟨rfl, rfl, by simp [a, arenaLen]⟩
  refine ⟨a, ?_, hwf, by simp [a, arenaLen], fun i => by rw [arenaCell_eq_append hwf]; simp [a]⟩
  unfold Kernel.verified_arena.Arena.Insts.CoreDefaultDefault.default Kernel.storage.Base.new
  simp [a, lift, alloc.sync.Arc.new]

private theorem arena_len_eq {α : Type} {a : Kernel.verified_arena.Arena α} {n : Usize}
    (h : arenaLen a = n.val) : Kernel.verified_arena.Arena.len a = Result.ok n := by
  unfold Kernel.verified_arena.Arena.len
  simp only [alloc.sync.Arc.deref, lift, bind_ok, Kernel.storage.Base.impl.len]
  have hsum : a.base.len.val + (alloc.vec.Vec.len a.tail).val = n.val := by
    simpa [arenaLen, alloc.vec.Vec.len] using h
  obtain ⟨z, hz, hzVal, _⟩ := wp_eq_ok (UScalar.add_bv_spec (x := a.base.len) (y := alloc.vec.Vec.len a.tail) (by scalar_tac))
  have : z = n := UScalar.eq_of_val_eq (by omega)
  subst this; exact hz

private theorem arena_push_exists {α : Type} {a : Kernel.verified_arena.Arena α} (x : α)
    (hsmall : arenaLen a < Usize.max) :
    ∃ a', Kernel.verified_arena.Arena.push a x = Result.ok a' := by
  obtain ⟨v', hv', _⟩ := vec_push_exists a.tail x (by simp only [arenaLen] at hsmall; omega)
  exact ⟨{ a with tail := v' }, by unfold Kernel.verified_arena.Arena.push; rw [hv', bind_ok]⟩

private theorem arena_try_get_zero {α : Type} {a : Kernel.verified_arena.Arena α} {x : α}
    (h0 : arenaCell a 0 = some x) :
    Kernel.verified_arena.Arena.try_get a 0#usize = Result.ok (some x) := by
  simp only [arenaCell, Nat.zero_le, ↓reduceDIte] at h0
  split at h0
  · rename_i hex
    have hch := Classical.choose_spec hex
    rw [h0] at hch
    exact hch
  · cases h0

private theorem arena_index_zero {α : Type} {a : Kernel.verified_arena.Arena α} {x : α}
    (h0 : arenaCell a 0 = some x) :
    Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a 0#usize = Result.ok x := by
  have ht := arena_try_get_zero h0
  unfold Kernel.verified_arena.Arena.try_get at ht
  unfold Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Kernel.verified_arena.Arena.get
  simp only [lift, bind_ok] at ht ⊢
  rw [ht, bind_ok]; rfl

/-- `Universes.default` succeeds and produces a 1-slot `LevelArenaWF` with slot `0 ↦ Univ.Zero`. -/
theorem universes_default_wf (hExt : WitnessExtLaws) :
    ∃ u : Kernel.term.Universes,
      Kernel.term.Universes.Insts.CoreDefaultDefault.default = Result.ok u ∧
      LevelArenaWF u.levels ∧ arenaLen u.levels = 1 ∧
      arenaCell u.levels 0 = some .Zero ∧ (∀ i, i ≠ 0 → arenaCell u.levels i = none) ∧
      Kernel.term.Universes.level u .Zero = Result.ok (0#u32, u) := by
  obtain ⟨a0, ha0, ha0WF, ha0Len, ha0None⟩ := arena_default_wf (α := Kernel.level_ast.Univ)
  have hmaxPos : 0 < Usize.max := by have := usize_max_ge_10; omega
  obtain ⟨a1, ha1⟩ := arena_push_exists (a := a0) .Zero (by rw [ha0Len]; exact hmaxPos)
  obtain ⟨ha1WF, _, ha1Len, ha1Cell0, ha1Other⟩ := arena_push_spec ha0WF (by rw [ha0Len]; omega) ha1
  rw [ha0Len] at ha1Len ha1Cell0 ha1Other
  have hwf1 : LevelArenaWF a1 := {
    mem := ha1WF, zeroAt0 := ha1Cell0
    earlier := fun i u h => by
      by_cases hi : i = 0
      · subst hi; rw [ha1Cell0] at h; cases Option.some.inj h; trivial
      · rw [ha1Other i hi, ha0None] at h; cases h
  }
  obtain ⟨it1, hit1, hit1Eq⟩ := interner_insert_empty hExt
    Kernel.level_ast.Univ.Insts.CoreHashHash Kernel.level_ast.Univ.Insts.CoreCmpEq
    Kernel.level_ast.Univ.Insts.Leap_kernelStorageStableHash Kernel.level_ast.Univ.Insts.CoreCloneClone .Zero 0#u32
  have hget0 := interner_get_empty (V := U32)
    Kernel.level_ast.Univ.Insts.CoreHashHash Kernel.level_ast.Univ.Insts.CoreCmpEq
    Kernel.level_ast.Univ.Insts.Leap_kernelStorageStableHash Kernel.level_ast.Univ.Insts.CoreCloneClone .Zero
  have hget1 : Kernel.verified_interner.Interner.get
      Kernel.level_ast.Univ.Insts.CoreHashHash Kernel.level_ast.Univ.Insts.CoreCmpEq
      Kernel.level_ast.Univ.Insts.Leap_kernelStorageStableHash Kernel.level_ast.Univ.Insts.CoreCloneClone
      it1 .Zero = Result.ok (some 0#u32) := by
    rw [hit1Eq]
    unfold Kernel.verified_interner.Interner.get Kernel.storage.Map.get std.collections.hash.map.HashMap.get
    simp [emptyInterner, emptyHashMap, KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase,
      KernelModel.FiniteMap.empty, KernelModel.FiniteMap.search, lift, alloc.sync.Arc.deref,
      core.borrow.Borrow.Blanket.borrow,
      Kernel.level_ast.Univ.Insts.CoreCmpEq, Kernel.level_ast.Univ.Insts.CoreCmpPartialEqUniv,
      Kernel.level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq]
  refine ⟨{ levels := a1, map := it1 }, ?_, hwf1, ha1Len, ha1Cell0, fun i hi => (ha1Other i hi).trans (ha0None i), ?_⟩
  · unfold Kernel.term.Universes.Insts.CoreDefaultDefault.default Kernel.term.Universes.level
      Kernel.verified_level_store.intern
    rw [ha0, bind_ok, interner_default_eq, bind_ok, arena_len_eq (n := 0#usize) ha0Len, bind_ok]
    have hneMax : (0#usize = core.num.Usize.MAX) = False := propext ⟨fun h => by
      have hv := congrArg UScalar.val h
      have := usize_max_ge_10
      change 0 = Usize.max at hv; omega, False.elim⟩
    have hnotGt : (0#usize > UScalar.cast .Usize core.num.U32.MAX) = False := propext ⟨fun h => by
      have hv : (0#usize).val > (UScalar.cast .Usize core.num.U32.MAX : Usize).val := h
      change 0 > _ at hv; omega, False.elim⟩
    have hcast0 : (UScalar.cast .U32 0#usize : U32) = 0#u32 :=
      UScalar.eq_of_val_eq (by
        show (BitVec.setWidth 32 (0#usize).bv).toNat = 0
        rw [BitVec.toNat_setWidth]; simp [UScalar.bv])
    simp only [Kernel.verified_level_store.fits, bind_ok, ↓reduceIte, hget0, lift,
      hneMax, hnotGt, hcast0, ha1, hit1, core.option.Option.expect, Result.ofOption]
    refine bind_step (m := _) (by refine bind_step (m := Result.ok 0#u32) rfl rfl) rfl
  · unfold Kernel.term.Universes.level Kernel.verified_level_store.intern
    rw [arena_len_eq (n := 1#usize) ha1Len, bind_ok]
    simp only [Kernel.verified_level_store.fits, bind_ok, ↓reduceIte, hget1, lift,
      cast_usize_u32 0#u32 0#usize rfl, arena_try_get_zero ha1Cell0,
      Kernel.verified_level_store.same, core.option.Option.expect, Result.ofOption]
    refine bind_step (m := Result.ok 0#u32) rfl rfl

/-- `Terms.new` succeeds and produces a well-formed empty `Terms` with `arenaLen nodes = arenaLen meta = 0`
and `t₀.u.levels[0] = Univ.Zero`. -/
theorem terms_new_wf (hExt : WitnessExtLaws) :
    ∃ t₀ : Kernel.term.Terms,
      Kernel.term.Terms.new = Result.ok t₀ ∧
      InMemoryArenaWF t₀.scope.nodes ∧ InMemoryArenaWF t₀.scope.meta ∧
      arenaLen t₀.scope.nodes = 0 ∧ arenaLen t₀.scope.meta = 0 ∧
      (∀ i, arenaCell t₀.scope.nodes i = none) ∧ (∀ i, arenaCell t₀.scope.meta i = none) ∧
      t₀.scope.base_len = 0#usize ∧ t₀.scope.hints.heads = emptyInterner U32 U32 ∧ t₀.scope.hints.packed = none ∧
      LevelArenaWF t₀.u.levels ∧ arenaLen t₀.u.levels = 1 ∧ arenaCell t₀.u.levels 0 = some .Zero ∧
      Kernel.term.Universes.level t₀.u .Zero = Result.ok (0#u32, t₀.u) ∧
      NodesLevelsWF t₀ ∧ MetaWF (EvalWorld.seed t₀) := by
  obtain ⟨an, han, hanWF, hanLen, hanNone⟩ := arena_default_wf (α := Kernel.expr_ast.Node)
  obtain ⟨am, ham, hamWF, hamLen, hamNone⟩ := arena_default_wf (α := Kernel.scope_backend.Meta)
  obtain ⟨u0, hu0, hu0WF, hu0Len, hu0Zero, _, hu0Lvl0⟩ := universes_default_wf hExt
  have hst : ∃ st : Kernel.scope_backend.Storage,
      Kernel.scope_backend.Storage.Insts.CoreDefaultDefault.default = Result.ok st ∧
      st.nodes = an ∧ st.meta = am ∧ st.base_len = 0#usize ∧ st.hints.heads = emptyInterner U32 U32 ∧
      st.hints.packed = none := by
    unfold Kernel.scope_backend.Storage.Insts.CoreDefaultDefault.default
      Kernel.scope_backend.TermHints.Insts.CoreDefaultDefault.default
      Kernel.verified_cache.Cache.Insts.CoreDefaultDefault.default
      core.option.Option.Insts.CoreDefaultDefault.default
    simp only [han, ham, interner_default_eq, hashmap_default_eq, bind_ok]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨st, hstEq, hstN, hstM, hstB, hstH, hstP⟩ := hst
  refine ⟨{ scope := st, u := u0,
            instantiated := emptyHashMap U32 U32 Kernel.rustc_hash.FxBuildHasher,
            instance_params := alloc.vec.Vec.new U32,
            instance_levels := alloc.vec.Vec.new U32 }, ?_,
    hstN ▸ hanWF, hstM ▸ hamWF, hstN ▸ hanLen, hstM ▸ hamLen,
    hstN ▸ hanNone, hstM ▸ hamNone, hstB, hstH, hstP, hu0WF, hu0Len, hu0Zero, hu0Lvl0, ?_, ?_⟩
  · unfold Kernel.term.Terms.new Kernel.term.Terms.Insts.CoreDefaultDefault.default
    rw [hstEq, bind_ok, hu0, bind_ok, hashmap_default_eq, bind_ok]
    simp [alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  · exact ⟨(fun i _ h => by rw [hstN, hanNone] at h; cases h),
           (fun i _ _ _ h => by rw [hstN, hanNone] at h; cases h)⟩
  · exact {
      looseExact := fun _ _ hm => by dsimp [EvalWorld.seed] at hm; rw [hstM, hamNone] at hm; cases hm
      largeBound := fun _ _ hm => by dsimp [EvalWorld.seed] at hm; rw [hstM, hamNone] at hm; cases hm
      keySupportEq := fun _ _ hm => by dsimp [EvalWorld.seed] at hm; rw [hstM, hamNone] at hm; cases hm
      maskExact := fun _ _ hm => by dsimp [EvalWorld.seed] at hm; rw [hstM, hamNone] at hm; cases hm
      freeSound := fun _ _ hm => by dsimp [EvalWorld.seed] at hm; rw [hstM, hamNone] at hm; cases hm
      noParamSound := fun _ _ hm => by dsimp [EvalWorld.seed] at hm; rw [hstM, hamNone] at hm; cases hm
    }

private theorem tableInv_of_empty {T : Type} {tbl : Kernel.table.Table T} {P : U32 → U32 → T → Prop}
    (h : tbl.slots.val = []) : TableInv tbl P :=
  fun _ hi => by rw [h] at hi; exact absurd hi (Nat.not_lt_zero _)

private theorem hashMapInv_of_empty {K V S A : Type} {hm : std.collections.hash.map.HashMap K V S A}
    {P : K → V → Prop} (h : hm.contents.entries = []) : HashMapInv hm P :=
  fun _ _ hmem => by rw [h] at hmem; cases hmem

/-- `InitStore` witness: `Store::default()` (which calls `Store::init`) succeeds and produces a
concrete initial `s₀` satisfying `StoreInv (EvalWorld.seed t₀) s₀` and `SliceStore (EvalWorld.seed t₀) env₀ s₀`. -/
theorem store_default_wf (hExt : WitnessExtLaws) {t₀ : Kernel.term.Terms} {env₀ : Kernel.env.Environment}
    (ht0Zero : arenaCell t₀.u.levels 0 = some .Zero) :
    ∃ s₀ : Kernel.nbe.Store,
      Kernel.nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s₀ ∧
      StoreInv (EvalWorld.seed t₀) s₀ ∧ SliceStore (EvalWorld.seed t₀) env₀ s₀ ∧
      arenaLen s₀.u.levels = 1 ∧ arenaCell s₀.u.levels 0 = some .Zero ∧
      s₀.vals.val.length = 1 ∧ s₀.envs.val.length = 1 ∧
      s₀.scopes.contents.entries = [] ∧ s₀.last_scope.2.2.2 = 0#u32 ∧
      s₀.sorts.slots.val = [] ∧ s₀.sorts.len = 0#usize ∧ s₀.sorts.limit = 0#usize ∧
      s₀.vars.slots.val = [] ∧ s₀.vars.len = 0#usize ∧ s₀.vars.limit = 0#usize ∧
      s₀.extended.slots.val = [] ∧ s₀.extended.len = 0#usize ∧ s₀.extended.limit = 0#usize ∧
      s₀.extended.id_mask = 0#u32 ∧ s₀.consts.slots.val = [] ∧ s₀.prop_val = UNUSED_V := by
  obtain ⟨u0, hu0, hu0WF, hu0Len, hu0Zero, _, _⟩ := universes_default_wf hExt
  have hmaxPos : 0 < Usize.max := by have := usize_max_ge_10; omega
  have hdef : ∃ s₀ : Kernel.nbe.Store,
      Kernel.nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s₀ ∧ s₀.u = u0 ∧
      s₀.vals.val = [{ val := .Unused, whnf_or_domain := Kernel.nbe.NONE, red := Kernel.nbe.NONE }] ∧
      s₀.spines.val = [{ start := 0#u32, len := 0#u32 }] ∧
      s₀.envs.val = [{ parent := Kernel.nbe.ROOT, value := 0#u32, len := 0#u32,
                       subst := Kernel.nbe.NONE, frame_start := Kernel.nbe.NONE,
                       base := Kernel.nbe.ROOT, presence := 0#u64,
                       pruned := Kernel.nbe.ROOT, pruned_before := Kernel.nbe.ROOT }] ∧
      s₀.lists.val = [Std.Array.to_slice (Std.Array.empty U32 : Array U32 0#usize)] ∧
      s₀.frame_values.val = [] ∧ s₀.spine_args.val = [] ∧
      s₀.extended.slots.val = [] ∧ s₀.extended.len = 0#usize ∧ s₀.extended.limit = 0#usize ∧ s₀.extended.id_mask = 0#u32 ∧
      s₀.insts.slots.val = [] ∧ s₀.insts.epoch = 1#u32 ∧
      s₀.scopes.contents.entries = [] ∧ s₀.last_scope.2.2.2 = 0#u32 ∧
      s₀.sorts.slots.val = [] ∧ s₀.sorts.len = 0#usize ∧ s₀.sorts.limit = 0#usize ∧
      s₀.vars.slots.val = [] ∧ s₀.vars.len = 0#usize ∧ s₀.vars.limit = 0#usize ∧
      s₀.imported.slots.val = [] ∧ s₀.prop_val = Kernel.nbe.UNUSED ∧ s₀.subst_ids.slots.val = [] ∧
      s₀.eval.slots.val = [] ∧ s₀.consts.slots.val = [] ∧ s₀.infer.slots.val = [] ∧
      s₀.const_infer.slots.val = [] ∧ s₀.const_types.contents.entries = [] ∧
      s₀.types.contents.entries = [] ∧ s₀.props.contents.entries = [] ∧
      s₀.level_eqs.contents.entries = [] ∧
      (∀ idx : Fin 2, (s₀.equal.val[idx.val]'(by rw [s₀.equal.property]; exact idx.isLt)).slots.val = []) := by
    unfold Kernel.nbe.Store.Insts.CoreDefaultDefault.default
    rw [hu0, bind_ok]
    have hArr : core.default.DefaultArray.default 2#usize
        (Kernel.table.Table.Insts.CoreDefaultDefault (BuiltinCopy Unit) Kernel.Tuple.Insts.CoreDefaultDefault) =
        Result.ok (Array.repeat 2#usize
          ({ slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := () } : Kernel.table.Table Unit)) := by
      unfold core.default.DefaultArray.default
      simp [Kernel.table.Table.Insts.CoreDefaultDefault, Kernel.table.Table.Insts.CoreDefaultDefault.default,
        Kernel.Tuple.Insts.CoreDefaultDefault, Tuple.Insts.CoreDefaultDefault.default]
    simp only [hArr, bind_ok]
    simp only [hashmap_default_eq,
      Kernel.table.Table.Insts.CoreDefaultDefault,
      Kernel.table.Table.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      Kernel.nbe.env_index.EnvIndex.Insts.CoreDefaultDefault.default,
      Kernel.nbe.env_index.NeuIndex.Insts.CoreDefaultDefault.default,
      Kernel.table.Lossy.Insts.CoreDefaultDefault.default,
      Kernel.nbe.V.Insts.CoreDefaultDefault, Kernel.nbe.V.Insts.CoreDefaultDefault.default,
      Kernel.nbe.EnvId.Insts.CoreDefaultDefault, Kernel.nbe.EnvId.Insts.CoreDefaultDefault.default,
      Kernel.nbe.List.Insts.CoreDefaultDefault, Kernel.nbe.List.Insts.CoreDefaultDefault.default,
      Kernel.Tuple.Insts.CoreDefaultDefault, Tuple.Insts.CoreDefaultDefault.default,
      Kernel.Pair.Insts.CoreDefaultDefault, Pair.Insts.CoreDefaultDefault.default,
      Kernel.TupleVUT.Insts.CoreDefaultDefault, TupleVUT.Insts.CoreDefaultDefault.default,
      core.default.DefaultU32, core.default.DefaultUsize,
      Kernel.nbe.Store.init, Kernel.nbe.Slot.new, bind_ok, lift]
    obtain ⟨vv, hvv, hvvVal⟩ := vec_push_exists (alloc.vec.Vec.new Kernel.nbe.Slot)
      { val := .Unused, whnf_or_domain := Kernel.nbe.NONE, red := Kernel.nbe.NONE } hmaxPos
    obtain ⟨vsp, hvsp, hvspVal⟩ := vec_push_exists (alloc.vec.Vec.new Kernel.nbe.Spine) { start := 0#u32, len := 0#u32 } hmaxPos
    obtain ⟨venv, hvenv, hvenvVal⟩ := vec_push_exists (alloc.vec.Vec.new Kernel.nbe.EnvNode)
      { parent := Kernel.nbe.ROOT, value := 0#u32, len := 0#u32, subst := Kernel.nbe.NONE,
        frame_start := Kernel.nbe.NONE, base := Kernel.nbe.ROOT, presence := 0#u64,
        pruned := Kernel.nbe.ROOT, pruned_before := Kernel.nbe.ROOT } hmaxPos
    obtain ⟨vlst, hvlst, hvlstVal⟩ := vec_push_exists (alloc.vec.Vec.new (Slice U32))
      (Std.Array.to_slice (Std.Array.empty U32 : Array U32 0#usize)) hmaxPos
    rw [hvv, bind_ok, hvsp, bind_ok, hvenv, bind_ok, hvlst, bind_ok]
    have hhm : ∀ (hEq : core.cmp.Eq (Slice U32)) (hHash : core.hash.Hash (Slice U32)),
        ∃ p, std.collections.hash.map.HashMap.insert hEq hHash
          Kernel.rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
          (emptyHashMap (Slice U32) Kernel.nbe.List Kernel.rustc_hash.FxBuildHasher)
          (Std.Array.to_slice (Std.Array.empty U32 : Array U32 0#usize)) 0#u32 = Result.ok p := by
      intro hEq hHash
      unfold std.collections.hash.map.HashMap.insert KernelModel.withContents
      have hle : (KernelModel.FiniteMap.empty.put (Std.Array.to_slice (Std.Array.empty U32 : Array U32 0#usize)) 0#u32).entries.length ≤ Usize.max := by
        simp [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, KernelModel.FiniteMap.empty]; omega
      exact ⟨(none, ⟨KernelModel.FiniteMap.empty.put (Std.Array.to_slice (Std.Array.empty U32 : Array U32 0#usize)) 0#u32, hle⟩), by
        simp only [emptyHashMap]
        refine bind_step (a := none) rfl ?_
        refine bind_step (a := ⟨KernelModel.FiniteMap.empty.put (Std.Array.to_slice (Std.Array.empty U32 : Array U32 0#usize)) 0#u32, hle⟩)
          (by simp only [hle, ↓reduceDIte]) rfl⟩
    obtain ⟨⟨_, hm⟩, hhmEq⟩ := hhm
      (Kernel.Box.Insts.CoreCmpEq alloc.alloc.Global (Kernel.Slice.Insts.CoreCmpEq core.cmp.EqU32))
      (Kernel.Box.Insts.CoreHashHash alloc.alloc.Global (Kernel.Slice.Insts.CoreHashHash Kernel.U32.Insts.CoreHashHash))
    rw [hhmEq, bind_ok]
    refine ⟨_, rfl, rfl, by simpa using hvvVal, by simpa using hvspVal, by simpa using hvenvVal, by simpa using hvlstVal,
      by simp, by simp, by simp, rfl, rfl, rfl, by simp, rfl,
      by simp [emptyHashMap, KernelModel.FiniteMap.empty], rfl,
      by simp, rfl, rfl, by simp, rfl, rfl, by simp, rfl, by simp,
      by simp, by simp, by simp, by simp,
      by simp [emptyHashMap, KernelModel.FiniteMap.empty],
      by simp [emptyHashMap, KernelModel.FiniteMap.empty],
      by simp [emptyHashMap, KernelModel.FiniteMap.empty],
      by simp [emptyHashMap, KernelModel.FiniteMap.empty],
      fun idx => by fin_cases idx <;> simp [Array.repeat, List.replicate]⟩
  obtain ⟨s₀, hs₀, hsu, hvals, hsp, henvs, hlst, hfv, hspa, hextS, hextL, hextLim, hextM,
    hinstS, hinstE, hscE, hls0, hsortsS, hsortsL, hsortsLim, hvarsS, hvarsL, hvarsLim,
    himpS, hpropV, hsubIdS, hevalS, hconstsS, hinfS, hciS, hctE, htyE, hprE, hleE, heqS⟩ := hdef
  have hNoneEq : Kernel.nbe.NONE = NONE_U32 := UScalar.eq_of_val_eq (by unfold Kernel.nbe.NONE NONE_U32 core.num.U32.MAX; rfl)
  have hRootEq : Kernel.nbe.ROOT = ROOT_ENV := UScalar.eq_of_val_eq (by unfold Kernel.nbe.ROOT ROOT_ENV; rfl)
  have hUnEq : Kernel.nbe.UNUSED = UNUSED_V := UScalar.eq_of_val_eq (by unfold Kernel.nbe.UNUSED UNUSED_V; rfl)
  have hEmptyArr : (Std.Array.empty U32 : Array U32 0#usize).val = [] :=
    List.eq_nil_of_length_eq_zero (Std.Array.empty U32).property
  have hStoreInv : StoreInv (EvalWorld.seed t₀) s₀ := {
    uLevelsWF := hsu ▸ hu0WF, srcZeroLevel := ht0Zero
    valsNonEmpty := ⟨by rw [hvals]; simp, by simp [hvals]⟩
    envsNonEmpty := ⟨by rw [henvs]; simp, by simp [henvs, hRootEq, hNoneEq, UNUSED_V]⟩
    listsNonEmpty := ⟨by rw [hlst]; simp, by simp [hlst, Array.to_slice, hEmptyArr]⟩
    spinesNonEmpty := ⟨by rw [hsp]; simp, by simp [hsp]⟩
    acyclic := ⟨
      (fun i hi => by
        have hi0 : i = 0 := by rw [hvals] at hi; simp at hi; omega
        subst hi0; simp [hvals]),
      (fun e he => by
        have he0 : e = 0#u32 := UScalar.eq_of_val_eq (by
          change e.val = 0; rw [henvs] at he; simp only [List.length_cons, List.length_nil] at he; omega)
        subst he0; refine ⟨0, NONE_U32, fun _ => none, ?_⟩
        have h0lt : (0#u32).val < s₀.envs.val.length := by rw [henvs]; simp
        simpa [henvs, hRootEq, hNoneEq] using EnvDenotes.root (s := s₀) (id := 0#u32) h0lt
          (by simp [henvs, hRootEq, ROOT_ENV]) (by simp [henvs]) (by simp [henvs, hNoneEq])
          (by simp [henvs, hRootEq, ROOT_ENV]) (by simp [henvs])),
      (fun i hi => by
        have hi0 : i = 0 := by rw [henvs] at hi; simp at hi; omega
        subst hi0; simp [henvs, hvals]),
      (fun i hi => by rw [hfv] at hi; exact absurd hi (Nat.not_lt_zero _)),
      (fun i hi => by rw [hspa] at hi; exact absurd hi (Nat.not_lt_zero _))⟩
    envIndexInv := fun i hi => by rw [hextS] at hi; exact absurd hi (Nat.not_lt_zero _)
    instsWF := by simp [LossyWF, hinstE]
    scopesInv := ⟨(fun _ _ hm => by rw [hscE] at hm; cases hm),
                  (fun _ _ _ h1 => by rw [hscE] at h1; cases h1),
                  (fun hne => absurd hls0 hne)⟩
    sortsInv := tableInv_of_empty hsortsS, varsInv := tableInv_of_empty hvarsS
    importedInv := tableInv_of_empty himpS, propValInv := fun hne => absurd (hpropV.trans hUnEq) hne
    substIdsInv := tableInv_of_empty hsubIdS, evalInv := tableInv_of_empty hevalS
    constsInv := tableInv_of_empty hconstsS, inferInv := tableInv_of_empty hinfS
    constInferInv := tableInv_of_empty hciS, constTypesInv := hashMapInv_of_empty hctE
    instsInv := fun _ hi => by rw [hinstS] at hi; exact absurd hi (Nat.not_lt_zero _)
    whnfOrDomainInv := fun v hv hne => by
      have hv0 : v.val = 0 := by rw [hvals] at hv; simp at hv; omega
      exact absurd (show (s₀.vals.val[v.val]'hv).whnf_or_domain = NONE_U32 by simp [hvals, hv0, hNoneEq]) hne
    redInv := fun v hv hne => by
      have hv0 : v.val = 0 := by rw [hvals] at hv; simp at hv; omega
      exact absurd (show (s₀.vals.val[v.val]'hv).red = NONE_U32 by simp [hvals, hv0, hNoneEq]) hne
    typesInv := hashMapInv_of_empty htyE, propsInv := hashMapInv_of_empty hprE
    equalInv := fun idx => tableInv_of_empty (heqS idx), levelEqsInv := hashMapInv_of_empty hleE
  }
  have hSlice : SliceStore (EvalWorld.seed t₀) env₀ s₀ := ⟨
    (fun i hi => by
      have hi0 : i = 0 := by rw [hvals] at hi; simp at hi; omega
      subst hi0; simp [hvals]),
    (fun i hi => by
      have hi0 : i = 0 := by rw [henvs] at hi; simp at hi; omega
      subst hi0; simp [henvs, hNoneEq])⟩
  exact ⟨s₀, hs₀, hStoreInv, hSlice, hsu ▸ hu0Len, hsu ▸ hu0Zero, by rw [hvals]; rfl, by rw [henvs]; rfl,
    hscE, hls0, hsortsS, hsortsL, hsortsLim, hvarsS, hvarsL, hvarsLim,
    hextS, hextL, hextLim, hextM, hconstsS, hpropV.trans hUnEq⟩

/-- Generic constructor: runs `Engine.new` on any well-formed `t` with initial store `s₀` and empty `env₀`. -/
private theorem engine_new_from_default (hExt : WitnessExtLaws)
    {t : Kernel.term.Terms} {env₀ : Kernel.env.Environment} {ctx₀ : Kernel.synthetic.Context}
    (hLive : ctx₀.live = false)
    (hnWF : InMemoryArenaWF t.scope.nodes) (hmWF : InMemoryArenaWF t.scope.meta)
    (hlen : arenaLen t.scope.nodes = arenaLen t.scope.meta)
    (hlWF : LevelArenaWF t.u.levels) (hNL : NodesLevelsWF t) (hMWF : MetaWF (EvalWorld.seed t)) :
    ∃ (s₀ : Kernel.nbe.Store) (en₀ : Kernel.nbe.Engine),
      Kernel.nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s₀ ∧
      Kernel.nbe.Engine.new t none none env₀ ctx₀ s₀ (alloc.vec.Vec.new U32) false false = Result.ok en₀ ∧
      SliceEngineWF (EvalWorld.seed t) en₀ ∧ en₀.t = t ∧ en₀.nodes.val = [] ∧
      arenaLen en₀.s.u.levels = 1 ∧ arenaCell en₀.s.u.levels 0 = some .Zero ∧
      en₀.s.vals.val.length = 1 ∧ en₀.s.envs.val.length = 1 ∧
      en₀.s.sorts.slots.val = [] ∧ en₀.s.sorts.len = 0#usize ∧ en₀.s.sorts.limit = 0#usize ∧
      en₀.s.vars.slots.val = [] ∧ en₀.s.vars.len = 0#usize ∧ en₀.s.vars.limit = 0#usize ∧
      en₀.s.extended.slots.val = [] ∧ en₀.s.extended.len = 0#usize ∧ en₀.s.extended.limit = 0#usize ∧
      en₀.s.extended.id_mask = 0#u32 ∧ en₀.s.consts.slots.val = [] ∧ en₀.s.prop_val = UNUSED_V := by
  obtain ⟨s₀, hs₀, hStore, hSlice, huLen, huZero, hvalsLen, henvsLen, hscE, hls0,
    hsortsS, hsortsL, hsortsLim, hvarsS, hvarsL, hvarsLim,
    hextS, hextL, hextLim, hextM, hconstsS, hpropV⟩ := store_default_wf hExt (t₀ := t) (env₀ := env₀) hlWF.zeroAt0
  have hNewRun : ∃ en₀,
      Kernel.nbe.Engine.new t none none env₀ ctx₀ s₀ (alloc.vec.Vec.new U32) false false = Result.ok en₀ ∧
      en₀.t = t ∧ en₀.nodes.val = [] ∧ en₀.s.u = s₀.u ∧ en₀.s.vals = s₀.vals ∧ en₀.s.envs = s₀.envs ∧
      en₀.s.sorts = s₀.sorts ∧ en₀.s.vars = s₀.vars ∧ en₀.s.extended = s₀.extended ∧
      en₀.s.consts = s₀.consts ∧ en₀.s.prop_val = s₀.prop_val := by
    unfold Kernel.nbe.Engine.new
    rcases hls : s₀.last_scope with ⟨lv, lb, lb1, ls⟩
    rw [hls] at hls0; dsimp only at hls0; subst hls0
    have hkn : Kernel.nbe.Known.new env₀ ctx₀ = Result.ok ctx₀.known := by
      unfold Kernel.nbe.Known.new Kernel.synthetic.known; rw [hLive]; simp
    obtain ⟨ad, had⟩ : ∃ ad, Kernel.nbe.reduction.Admission.new (alloc.vec.Vec.len s₀.vals) = Result.ok ad := by
      have hmul : (128#usize) * 1024#usize = Result.ok 131072#usize := usize_mul_eq 128#usize 1024#usize 131072#usize (by decide)
      unfold Kernel.nbe.reduction.Admission.new; rw [hmul, bind_ok]; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
    obtain ⟨ct, hct⟩ := hExt.cancelNever
    have hbud : Kernel.limits.Budget.unlimited = Result.ok { left := core.num.U64.MAX, cancel := ct, reached := none } := by
      unfold Kernel.limits.Budget.unlimited; rw [hct, bind_ok]
    have hClone : alloc.vec.CloneVec.clone core.clone.CloneU32 (alloc.vec.Vec.new U32) = Result.ok (alloc.vec.Vec.new U32) := by
      unfold alloc.vec.CloneVec.clone
      have hsc := empty_slice_clone_u32 (by simp)
      have hbind : ∀ {α β : Type} (a : α) (f : α → Result β), (Bind.bind (Result.ok a) f) = f a := fun _ _ => bind_ok _ _
      change (do let s ← Slice.clone (liftFun1 core.clone.impls.CloneU32.clone) (Slice.from [] (by simp)); Result.ok ({ slice := s } : alloc.vec.Vec U32)) = _
      rw [hsc, hbind]; rfl
    have hExtV : alloc.vec.Vec.extend_from_slice core.clone.CloneU32 (alloc.vec.Vec.new U32)
        (alloc.vec.Vec.deref (alloc.vec.Vec.new U32)) = Result.ok (alloc.vec.Vec.new U32) := by
      unfold alloc.vec.Vec.extend_from_slice
      have h0max : (alloc.vec.Vec.new U32).length + (alloc.vec.Vec.deref (alloc.vec.Vec.new U32)).length ≤ Usize.max := by
        simp [alloc.vec.Vec.new, alloc.vec.Vec.deref]
      rw [dif_pos h0max]
      have hcl : List.clone (liftFun1 core.clone.impls.CloneU32.clone) (alloc.vec.Vec.deref (alloc.vec.Vec.new U32)).val = Result.ok ⟨List.nil, rfl⟩ := rfl
      refine bind_step hcl rfl
    have hEmptyArr : (Std.Array.empty Kernel.expr_ast.Node : Array Kernel.expr_ast.Node 0#usize).val = [] :=
      List.eq_nil_of_length_eq_zero (Std.Array.empty Kernel.expr_ast.Node).property
    have h01 : (0#u32) + 1#u32 = Result.ok 1#u32 := rfl
    have hEntry : ∀ (hEq : core.cmp.Eq (alloc.vec.Vec U32 × Bool × Bool))
        (hHash : core.hash.Hash (alloc.vec.Vec U32 × Bool × Bool)),
        ∃ e back, std.collections.hash.map.HashMap.entry hEq hHash
          Kernel.rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
          s₀.scopes (alloc.vec.Vec.new U32, false, false) = Result.ok (e, back) ∧
          ∃ sc orBack, std.collections.hash.map.Entry.or_insert e 1#u32 = Result.ok (sc, orBack) := by
      intro hEq hHash
      unfold std.collections.hash.map.HashMap.entry std.collections.hash.map.Entry.or_insert
      have hsrch : KernelModel.FiniteMap.search { borrow := fun k => Result.ok k } hEq
          (alloc.vec.Vec.new U32, false, false) s₀.scopes.contents.entries = Result.ok none := by
        rw [hscE]; rfl
      have hsz : s₀.scopes.contents.entries.length + 1 ≤ Usize.max := by
        rw [hscE]; have := usize_max_ge_10; simp; omega
      simp only [hsrch, bind_ok, hsz, ↓reduceDIte]
      exact ⟨_, _, rfl, 1#u32, _, rfl⟩
    obtain ⟨e0, back0, hEnt0, sc0, orBack0, hOr0⟩ := hEntry _ _
    have hLenSc : std.collections.hash.map.HashMap.len s₀.scopes = Result.ok 0#usize := by
      unfold std.collections.hash.map.HashMap.len
      exact congrArg Result.ok (UScalar.eq_of_val_eq (by simp [hscE]))
    have hClr : alloc.vec.Vec.clear alloc.alloc.Global lv = Result.ok (alloc.vec.Vec.new U32) := rfl
    refine exists_bind_step (a := Sum.inl ()) ?_ ?_
    · rfl
    refine exists_bind_step (a := (none, none, env₀, ctx₀,
        { s₀ with scopes := back0 (orBack0 sc0), last_scope := (alloc.vec.Vec.new U32, false, false, sc0) }, sc0)) (by
      refine bind_step hLenSc ?_
      refine bind_step (nbe_id_eq 0#usize 0#u32 rfl (by decide)) ?_
      refine bind_step h01 ?_
      refine bind_step hClone ?_
      refine bind_step hEnt0 ?_
      refine bind_step hOr0 ?_
      refine bind_step hClr ?_
      refine bind_step hExtV rfl) ?_
    refine exists_bind_step hkn ?_
    refine exists_bind_step (m := lift _) rfl ?_
    refine exists_bind_step (m := core.option.Option.map_or _ none _ ()) rfl ?_
    refine exists_bind_step (m := lift _) rfl ?_
    refine exists_bind_step (m := core.option.Option.map_or _ none _ ()) rfl ?_
    refine exists_bind_step had ?_
    refine exists_bind_step (m := Kernel.table.Table.Insts.CoreDefaultDefault.default _ _) (by
      unfold Kernel.table.Table.Insts.CoreDefaultDefault.default
        Kernel.nbe.V.Insts.CoreDefaultDefault Kernel.nbe.V.Insts.CoreDefaultDefault.default
      refine bind_step (a := 0#u32) rfl rfl) ?_
    refine exists_bind_step hbud ?_
    exact ⟨_, rfl, rfl, by simp [Array.to_slice, hEmptyArr], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨en₀, hen₀, htEq, hndVal, hsuEq, hvalsEq, henvsEq, hsortsEq, hvarsEq, hextEq, hconstsEq, hpropEq⟩ := hNewRun
  obtain ⟨hWF, _⟩ := engine_new_spec (EvalWorld.seed t) t none none env₀ ctx₀ s₀
    (alloc.vec.Vec.new U32) false false hStore hSlice
    (fun _ _ _ _ h => by cases h) ⟨(fun _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
    hnWF hmWF hlen (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ => rfl) (fun _ => rfl) hlWF (fun _ => rfl) hNL hMWF rfl rfl rfl en₀ hen₀
  exact ⟨s₀, en₀, hs₀, hen₀, hWF, htEq, hndVal, hsuEq ▸ huLen, hsuEq ▸ huZero,
    hvalsEq ▸ hvalsLen, henvsEq ▸ henvsLen,
    hsortsEq ▸ hsortsS, hsortsEq ▸ hsortsL, hsortsEq ▸ hsortsLim,
    hvarsEq ▸ hvarsS, hvarsEq ▸ hvarsL, hvarsEq ▸ hvarsLim,
    hextEq ▸ hextS, hextEq ▸ hextL, hextEq ▸ hextLim, hextEq ▸ hextM,
    hconstsEq ▸ hconstsS, hpropEq ▸ hpropV⟩

/-! ### 2. Factored Helpers: Empty-Table Execution, `CachesInv` Monotonicity & Single-Slot `vals` Push -/

private theorem partialEqArray2_u32 (a b : Array U32 2#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b = Result.ok (decide (a = b)) := by
  have hal : a.val.length = 2 := by simp
  have hbl : b.val.length = 2 := by simp
  rcases ha : a.val with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp [ha] at hal
  rcases hb : b.val with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp [hb] at hbl
  unfold core.array.equality.PartialEqArray.eq
  simp only [Array.length, a.property, b.property, ↓reduceIte, ha, hb, List.zip, List.allM, bind_ok,
    core.cmp.PartialEqU32, core.cmp.impls.PartialEqU32.ne, core.cmp.impls.PartialEqU32.eq]
  have hab : (a = b) ↔ (a0 = b0 ∧ a1 = b1) := by
    constructor
    · intro h; subst h; rw [ha] at hb; simp at hb; exact hb
    · rintro ⟨rfl, rfl⟩
      cases a with | mk la =>
        cases b with | mk lb =>
          cases la with | cons x0 la1 =>
            cases la1 with | cons x1 la2 =>
              cases la2 with | nil =>
                cases lb with | cons y0 lb1 =>
                  cases lb1 with | cons y1 lb2 =>
                    cases lb2 with | nil =>
                      simp only [Array.val, Data.ListN.ListN.toList, List.cons.injEq, and_true] at ha hb
                      obtain ⟨rfl, rfl⟩ := ha; obtain ⟨rfl, rfl⟩ := hb; rfl
  have hpure : ∀ (x : Bool), (pure x : Result Bool) = Result.ok x := fun _ => rfl
  have hvalInj : ∀ (x y : U32), (x.val = y.val) ↔ (x = y) := fun x y => ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
  by_cases h0 : a0 = b0 <;> by_cases h1 : a1 = b1 <;> simp [hab, h0, h1, hpure, hvalInj]

private theorem from_elem_exists {T : Type} (cT : core.clone.Clone T) (x : T) (n : Usize)
    (hClone : cT.clone x = Result.ok x) :
    ∃ v, alloc.vec.from_elem cT x n = Result.ok v ∧ v.val = List.replicate n.val x := by
  obtain ⟨v, hv, h1, _⟩ := wp_eq_ok (alloc.vec.from_elem_spec cT x n hClone)
  exact ⟨v, hv, h1⟩

private theorem table_grow_empty {T : Type} (cT : core.marker.Copy T) (dT : core.default.Default T)
    (tbl : Kernel.table.Table T) (hs : tbl.slots.val = []) (hl : tbl.len = 0#usize)
    (hClone : cT.cloneInst.clone tbl.filler = Result.ok tbl.filler) :
    ∃ tbl1 : Kernel.table.Table T,
      Kernel.table.Table.grow cT dT tbl = Result.ok tbl1 ∧
      tbl1.slots.val = List.replicate 1024 { key := Kernel.table.EMPTY, value := tbl.filler } ∧
      tbl1.len = 0#usize ∧ tbl1.shift = 54#u32 := by
  unfold Kernel.table.Table.grow
  have hlen0 : alloc.vec.Vec.len tbl.slots = 0#usize := UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.len, hs])
  have hSlotClone : (Kernel.table.Slot.Insts.CoreCloneClone cT.cloneInst).clone
      { key := Kernel.table.EMPTY, value := tbl.filler } =
      Result.ok { key := Kernel.table.EMPTY, value := tbl.filler } := by
    unfold Kernel.table.Slot.Insts.CoreCloneClone Kernel.table.Slot.Insts.CoreCloneClone.clone
    simp only [hClone, bind_ok]
    obtain ⟨k', hk', hkEq⟩ := wp_eq_ok (Array.clone_spec (clone := core.clone.CloneU32.clone) (s := Kernel.table.EMPTY)
      (fun _ _ => by simp [core.clone.CloneU32, core.clone.impls.CloneU32.clone]))
    subst hkEq; unfold core.array.CloneArray.clone; rw [hk', bind_ok]
  obtain ⟨v1, hv1, hv1Val⟩ := from_elem_exists (Kernel.table.Slot.Insts.CoreCloneClone cT.cloneInst)
    { key := Kernel.table.EMPTY, value := tbl.filler } 1024#usize hSlotClone
  refine ⟨{ tbl with slots := v1, limit := 784#usize, shift := 54#u32 }, ?_, hv1Val, hl, rfl⟩
  rw [hlen0, usize_min_slots]
  have h20 : (2#usize) * 0#usize = Result.ok 0#usize := usize_mul_eq 2#usize 0#usize 0#usize rfl
  have htz : core.num.Usize.trailing_zeros 1024#usize = Result.ok 10#u32 := by
    unfold core.num.Usize.trailing_zeros
    have hnb : 11 ≤ Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
    have h10 : StdModel.trailingZeros Usize.numBits (1024#usize).val = 10 :=
      trailingZeros_1024 Usize.numBits hnb
    simp only [h10, show (10 : Nat) < 2 ^ 32 by decide, ↓reduceDIte]; rfl
  have h64 : (64#u32) - 10#u32 = Result.ok 54#u32 := rfl
  have hd64 : (1024#usize) / 64#usize = Result.ok 16#usize := usize_div_eq 1024#usize 64#usize 16#usize (by decide) rfl
  have hm49 : (16#usize) * 49#usize = Result.ok 784#usize := usize_mul_eq 16#usize 49#usize 784#usize rfl
  have hsub : (1024#usize) - 1#usize = Result.ok 1023#usize := usize_sub_eq 1024#usize 1#usize 1023#usize (by decide) rfl
  simp only [h20, bind_ok, lift, core.cmp.impls.OrdUsize.max,
    show (1024#usize < 0#usize) = False from by decide, ↓reduceIte, hv1, core.mem.replace,
    htz, h64, hd64, hm49, hsub, alloc.vec.IntoIteratorVec.into_iter]
  refine bind_step (m := Result.ok tbl.slots) rfl ?_
  have hgl := Kernel.table.Table.grow_loop0.eq_def cT dT tbl.slots
    { slots := v1, len := tbl.len, limit := 784#usize, shift := 54#u32, filler := tbl.filler } 1023#usize
  have hnext : alloc.vec.into_iter.IteratorIntoIter.next tbl.slots = Result.ok (none, tbl.slots) := by
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split
    · rfl
    · rename_i h; rw [hs] at h; cases h
  rw [hgl]; refine bind_step hnext rfl

private theorem table_home_54 {T : Type} (cT : core.marker.Copy T) (dT : core.default.Default T)
    (tbl1 : Kernel.table.Table T) (key : U64) (hsh : tbl1.shift = 54#u32) :
    ∃ idx : Usize, Kernel.table.Table.home cT dT tbl1 key = Result.ok idx ∧ idx.val < 1024 := by
  unfold Kernel.table.Table.home; rw [hsh]
  let mul := core.num.U64.wrapping_mul key 11400714819323198485#u64
  obtain ⟨i1, hi1, hi1Val, _⟩ := wp_eq_ok (UScalar.ShiftRight_spec mul 54#u32 (by decide))
  rw [lift, bind_ok, hi1, bind_ok]
  refine ⟨UScalar.cast .Usize i1, rfl, ?_⟩
  have hlt1 : i1.val < 1024 := by
    have hbd : mul.val < 2 ^ 64 := mul.hBounds
    rw [hi1Val]; simp only [Nat.shiftRight_eq_div_pow]
    change mul.val / 2 ^ 54 < 1024; omega
  have hcast : (UScalar.cast .Usize i1).val = i1.val := by
    have hnb := usize_numBits_ge_32
    have hpow : 1024 < 2 ^ UScalarTy.Usize.numBits := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hnb; omega
    simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by change i1.val < 2 ^ UScalarTy.Usize.numBits; omega)
  omega

private theorem table_words_exists (key : U64) : ∃ kw, Kernel.table.words key = Result.ok kw := by
  unfold Kernel.table.words
  obtain ⟨hi, hhi, _⟩ := wp_eq_ok (UScalar.ShiftRight_IScalar_spec key 32#i32 (by decide) (by decide))
  rw [hhi, bind_ok, lift, bind_ok, lift, bind_ok]; exact ⟨_, rfl⟩

private theorem table_insert_empty {T : Type} (cT : core.marker.Copy T) (dT : core.default.Default T)
    (tbl : Kernel.table.Table T) (key : U64) (val : T)
    (hs : tbl.slots.val = []) (hl : tbl.len = 0#usize) (hlim : tbl.limit = 0#usize)
    (hClone : cT.cloneInst.clone tbl.filler = Result.ok tbl.filler) :
    ∃ (tbl' : Kernel.table.Table T) (idx : Usize) (kw : Array U32 2#usize),
      Kernel.table.words key = Result.ok kw ∧
      Kernel.table.Table.insert cT dT tbl key val = Result.ok tbl' ∧
      idx.val < 1024 ∧ tbl'.slots.val.length = 1024 ∧ tbl'.len = 1#usize ∧
      Kernel.table.Table.home cT dT tbl' key = Result.ok idx ∧
      (∀ (h : idx.val < tbl'.slots.val.length), tbl'.slots.val[idx.val]'h = { key := kw, value := val }) ∧
      ∀ j (hj : j < tbl'.slots.val.length), j ≠ idx.val → (tbl'.slots.val[j]'hj).key = EMPTY_KEY := by
  obtain ⟨tbl1, hgrow, hslots1, hlen1, hsh1⟩ := table_grow_empty cT dT tbl hs hl hClone
  obtain ⟨idx, hhomeEq, hidxLt⟩ := table_home_54 cT dT tbl1 key hsh1
  obtain ⟨kw, hkw⟩ := table_words_exists key
  have hlt1 : idx.val < tbl1.slots.val.length := by rw [hslots1, List.length_replicate]; exact hidxLt
  have hget1 : tbl1.slots.val[idx.val]'hlt1 = { key := Kernel.table.EMPTY, value := tbl.filler } := by
    simp only [hslots1, List.getElem_replicate]
  have hidxOk := vec_index_eq hlt1 hget1
  have hmutOk := vec_index_mut_eq hlt1 hget1
  let tbl' : Kernel.table.Table T :=
    { tbl1 with slots := { slice := tbl1.slots.slice.set idx { key := kw, value := val } }, len := 1#usize }
  have hsetVal : tbl'.slots.val = tbl1.slots.val.set idx.val { key := kw, value := val } :=
    Slice.set_val_eq tbl1.slots.slice idx { key := kw, value := val }
  have hEmptyEq : Kernel.table.EMPTY = EMPTY_KEY := by unfold Kernel.table.EMPTY EMPTY_KEY core.num.U32.MAX; rfl
  refine ⟨tbl', idx, kw, hkw, ?_, hidxLt, by rw [hsetVal, List.length_set, hslots1, List.length_replicate], rfl,
    by unfold Kernel.table.Table.home at hhomeEq ⊢; simpa [tbl', hsh1] using hhomeEq,
    fun _ => by simp only [hsetVal, List.getElem_set_self],
    fun j hj hne => by
      have hget : tbl'.slots.val[j]'hj = { key := Kernel.table.EMPTY, value := tbl.filler } := by
        simp only [hsetVal, List.getElem_set_ne (Ne.symm hne), hslots1, List.getElem_replicate]
      rw [hget]; exact hEmptyEq⟩
  unfold Kernel.table.Table.insert
  rw [hl, hlim]; simp only [le_refl, ↓reduceIte, hgrow, bind_ok]
  have hlen1024 : alloc.vec.Vec.len tbl1.slots = 1024#usize := vec_len_eq (by rw [hslots1, List.length_replicate]; rfl)
  have hsub : (1024#usize) - 1#usize = Result.ok 1023#usize := usize_sub_eq 1024#usize 1#usize 1023#usize (by decide) rfl
  rw [hlen1024, hsub, bind_ok, hhomeEq, bind_ok, hkw, bind_ok, Kernel.table.Table.insert_loop.eq_def,
    hidxOk, bind_ok, partialEqArray2_u32]
  simp only [decide_true, bind_ok, ↓reduceIte]; unfold Kernel.table.Table.insert_at
  rw [hkw, bind_ok, hmutOk, bind_ok]
  simp only [hlen1, usize_add_eq 0#usize 1#usize 1#usize rfl, bind_ok]; rfl

private theorem table_get_single {T : Type} (cT : core.marker.Copy T) (dT : core.default.Default T)
    (tbl' : Kernel.table.Table T) (key : U64) (val : T) (idx : Usize) (kw : Array U32 2#usize)
    (hkw : Kernel.table.words key = Result.ok kw) (hne : kw ≠ EMPTY_KEY)
    (hidxLt : idx.val < 1024) (hlen : tbl'.slots.val.length = 1024) (htlen : tbl'.len = 1#usize)
    (hhome : Kernel.table.Table.home cT dT tbl' key = Result.ok idx)
    (hslot : ∀ (h : idx.val < tbl'.slots.val.length), tbl'.slots.val[idx.val]'h = { key := kw, value := val }) :
    Kernel.table.Table.get cT dT tbl' key = Result.ok (some val) := by
  unfold Kernel.table.Table.get
  rw [htlen]; simp only [show (1#usize = 0#usize) = False from by decide, ↓reduceIte]
  have hlen1024 : alloc.vec.Vec.len tbl'.slots = 1024#usize := vec_len_eq (by rw [hlen]; rfl)
  have hsub : (1024#usize) - 1#usize = Result.ok 1023#usize := usize_sub_eq 1024#usize 1#usize 1023#usize (by decide) rfl
  rw [hlen1024, hsub, bind_ok, hhome, bind_ok, hkw, bind_ok, Kernel.table.Table.get_loop.eq_def]
  have hlt : idx.val < tbl'.slots.val.length := by omega
  have hget := vec_index_eq hlt (hslot hlt)
  have hEmptyEq : Kernel.table.EMPTY = EMPTY_KEY := by unfold Kernel.table.EMPTY EMPTY_KEY core.num.U32.MAX; rfl
  rw [hget, bind_ok, partialEqArray2_u32, hEmptyEq]
  simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, bind_ok, partialEqArray2_u32]; simp

private theorem table_probe_empty {T : Type} (cT : core.marker.Copy T) (dT : core.default.Default T)
    (tbl : Kernel.table.Table T) (key : U64)
    (hs : tbl.slots.val = []) (hl : tbl.len = 0#usize) (hlim : tbl.limit = 0#usize)
    (hClone : cT.cloneInst.clone tbl.filler = Result.ok tbl.filler) :
    ∃ (tbl1 : Kernel.table.Table T) (idx : Usize),
      Kernel.table.Table.probe cT dT tbl key = Result.ok (.Vacant idx, tbl1) ∧
      idx.val < 1024 ∧
      tbl1.slots.val = List.replicate 1024 { key := Kernel.table.EMPTY, value := tbl.filler } ∧
      tbl1.len = 0#usize := by
  obtain ⟨tbl1, hgrow, hslots1, hlen1, hsh1⟩ := table_grow_empty cT dT tbl hs hl hClone
  obtain ⟨idx, hhomeEq, hidxLt⟩ := table_home_54 cT dT tbl1 key hsh1
  obtain ⟨kw, hkw⟩ := table_words_exists key
  refine ⟨tbl1, idx, ?_, hidxLt, hslots1, hlen1⟩
  unfold Kernel.table.Table.probe; rw [hl, hlim]; simp only [le_refl, ↓reduceIte, hgrow, bind_ok]
  have hlen1024 : alloc.vec.Vec.len tbl1.slots = 1024#usize := vec_len_eq (by rw [hslots1, List.length_replicate]; rfl)
  have hsub : (1024#usize) - 1#usize = Result.ok 1023#usize := usize_sub_eq 1024#usize 1#usize 1023#usize (by decide) rfl
  rw [hlen1024, hsub, bind_ok, hhomeEq, bind_ok, hkw, bind_ok, Kernel.table.Table.probe_loop.eq_def]
  have hlt1 : idx.val < tbl1.slots.val.length := by rw [hslots1, List.length_replicate]; exact hidxLt
  have hget := vec_index_eq (x := { key := Kernel.table.EMPTY, value := tbl.filler }) hlt1
    (by simp only [hslots1, List.getElem_replicate])
  rw [hget, bind_ok, partialEqArray2_u32]; simp

private theorem table_words_pack (k0 k1 : U32) :
    ∃ key, Kernel.table.pack k0 k1 = Result.ok key ∧
      Kernel.table.words key = Result.ok (Array.make 2#usize (k0 :: k1 :: [])) := by
  let a64 : U64 := core.convert.num.FromU64U32.from k0
  let b64 : U64 := core.convert.num.FromU64U32.from k1
  obtain ⟨hi, hhi, _, hhiBv⟩ := wp_eq_ok (UScalar.ShiftLeft_IScalar_spec a64 32#i32 (UScalar.size .U64)
    (by decide) (by decide) rfl)
  let key : U64 := hi ||| b64
  refine ⟨key, by unfold Kernel.table.pack; rw [lift, bind_ok, hhi, bind_ok, lift, bind_ok], ?_⟩
  unfold Kernel.table.words
  obtain ⟨hi2, hhi2, _, hhi2Bv⟩ := wp_eq_ok (UScalar.ShiftRight_IScalar_spec key 32#i32 (by decide) (by decide))
  rw [hhi2, bind_ok, lift, bind_ok, lift, bind_ok]
  congr 1; congr 1; simp only [List.cons.injEq, and_true]
  constructor
  · apply u32_eq_of_bv
    have h1 : u32bv (UScalar.cast .U32 hi2) = BitVec.setWidth 32 (u64bv hi2) := rfl
    have h2 : u64bv hi2 = (u64bv hi ||| u64bv b64) >>> 32 := hhi2Bv
    have h3 : u64bv hi = (BitVec.setWidth 64 (u32bv k0)) <<< 32 := hhiBv
    have h4 : u64bv b64 = BitVec.setWidth 64 (u32bv k1) := rfl
    rw [h1, h2, h3, h4]; bv_decide
  · apply u32_eq_of_bv
    have h1 : u32bv (UScalar.cast .U32 key) = BitVec.setWidth 32 (u64bv hi ||| u64bv b64) := rfl
    have h3 : u64bv hi = (BitVec.setWidth 64 (u32bv k0)) <<< 32 := hhiBv
    have h4 : u64bv b64 = BitVec.setWidth 64 (u32bv k1) := rfl
    rw [h1, h3, h4]; bv_decide

private theorem table_words_u32 (l : U32) :
    Kernel.table.words (core.convert.num.FromU64U32.from l) = Result.ok (Array.make 2#usize (0#u32 :: l :: [])) := by
  let key : U64 := core.convert.num.FromU64U32.from l
  unfold Kernel.table.words
  obtain ⟨hi2, hhi2, _, hhi2Bv⟩ := wp_eq_ok (UScalar.ShiftRight_IScalar_spec key 32#i32 (by decide) (by decide))
  rw [hhi2, bind_ok, lift, bind_ok, lift, bind_ok]
  congr 1; congr 1; simp only [List.cons.injEq, and_true]
  constructor
  · apply u32_eq_of_bv
    have h1 : u32bv (UScalar.cast .U32 hi2) = BitVec.setWidth 32 (u64bv hi2) := rfl
    have h2 : u64bv hi2 = (BitVec.setWidth 64 (u32bv l)) >>> 32 := hhi2Bv
    have h0 : u32bv 0#u32 = 0#32 := rfl
    rw [h1, h2, h0]; bv_decide
  · apply u32_eq_of_bv
    have h1 : u32bv (UScalar.cast .U32 key) = BitVec.setWidth 32 (BitVec.setWidth 64 (u32bv l)) := rfl
    rw [h1]; bv_decide

/-- Monotonicity of `CachesInv` when all cache tables are identical and `StoreExtends s s'` holds
(with `whnfOrDomainInv` and `redInv` provided directly for any appended `vals` slots). -/
private theorem cachesInv_mono_tables {W : EvalWorld} {s s' : Kernel.nbe.Store}
    (hc : CachesInv W s) (hse : StoreExtends s s')
    (heval : s'.eval = s.eval) (hconsts : s'.consts = s.consts) (hinf : s'.infer = s.infer)
    (hci : s'.const_infer = s.const_infer) (hct : s'.const_types = s.const_types)
    (hinsts : s'.insts = s.insts) (hty : s'.types = s.types) (hpr : s'.props = s.props)
    (heq : s'.equal = s.equal) (hle : s'.level_eqs = s.level_eqs)
    (hscopes : s'.scopes = s.scopes) (hu : s'.u.levels = s.u.levels)
    (henvs : s'.envs = s.envs ∨ s.consts.slots.val = [])
    (hwd : ∀ (v : U32) (hv : v.val < s'.vals.val.length), (s'.vals.val[v.val]'hv).whnf_or_domain ≠ NONE_U32 →
      match (s'.vals.val[v.val]'hv).val with
      | .Neutral _ _ => WhnfPost W s' v (s'.vals.val[v.val]'hv).whnf_or_domain
      | .Lam _ _ _ | .Pi _ _ _ | .LamType _ _ _ => DomainPost W s' v (s'.vals.val[v.val]'hv).whnf_or_domain
      | _ => True)
    (hred : ∀ (v : U32) (hv : v.val < s'.vals.val.length),
      (s'.vals.val[v.val]'hv).red ≠ NONE_U32 → (s'.vals.val[v.val]'hv).red ≠ STUCK_U32 →
      WhnfPost W s' v (s'.vals.val[v.val]'hv).red) :
    CachesInv W s' := {
  evalInv := heval ▸ fun i hi hne => (hc.evalInv i hi hne).mono hse
  constsInv := fun i hi hne e he => by
    rcases henvs with hE | hEmp
    · generalize hct' : s'.consts = ct at hi hne ⊢; rw [hconsts] at hct'; subst hct'
      rw [hE] at he; exact (hc.constsInv i hi hne e he).mono hse
    · rw [hconsts, hEmp] at hi; exact absurd hi (Nat.not_lt_zero _)
  inferInv := fun i hi hne => by
    generalize hct' : s'.infer = ct at hi hne ⊢; rw [hinf] at hct'; subst hct'
    obtain ⟨hio, hreg, hif⟩ := hc.inferInv i hi hne
    refine ⟨hio.mono hse, ?_, fun W' hW' hsc => (hif W' hW' ?_).mono hse⟩
    · simpa [hscopes] using hreg
    · simpa [ScopeMatches, hscopes] using hsc
  constInferInv := fun i hi hne => by
    generalize hct' : s'.const_infer = ct at hi hne ⊢; rw [hci] at hct'; subst hct'
    obtain ⟨c, us, hn, hls, hct', hreg, hcc⟩ := hc.constInferInv i hi hne
    refine ⟨c, us, hn, ⟨hls.1, fun W' s'' hW' hs'' => hls.2 W' s'' hW' (hse.trans hs'')⟩,
      hct'.mono hse, ?_, fun W' hW' hsc => ?_⟩
    · simpa [hscopes] using hreg
    · obtain ⟨occ, rc, ls, t, h1, h2, h3, h4⟩ := hcc W' hW' (by simpa [ScopeMatches, hscopes] using hsc)
      exact ⟨occ, rc, ls, t, h1, h2, h3.mono hse, h4⟩
  constTypesInv := hct ▸ fun k vt hm => (hc.constTypesInv k vt hm).mono hse
  instsInv := hinsts ▸ fun i hi he k0 k1 hk => (hc.instsInv i hi he k0 k1 hk).mono hse
  whnfOrDomainInv := hwd, redInv := hred
  typesInv := hty ▸ fun v vt hm => (hc.typesInv v vt hm).mono hse
  propsInv := hpr ▸ fun ty b hm hb => (hc.propsInv ty b hm hb).mono hse
  equalInv := heq ▸ fun idx i hi hne => (hc.equalInv idx i hi hne).mono hse
  levelEqsInv := by
    intro p b hm; rw [hle] at hm; simpa [hu] using hc.levelEqsInv p b hm
}

/-- Shared preservation builder when pushing one new `Slot` (`whnf_or_domain = NONE, red = NONE`)
onto `en.s.vals` and updating only `sorts` or `vars`. -/
private theorem preservesEngine_push_val {W : EvalWorld} {en : Kernel.nbe.Engine}
    {v' : alloc.vec.Vec Kernel.nbe.Slot} {newVal : Kernel.nbe.Val}
    {sorts' vars' : Kernel.table.Table Kernel.nbe.V}
    (hen : SliceEngineWF W en)
    (hv' : v'.val = en.s.vals.val ++ [{ val := newVal, whnf_or_domain := Kernel.nbe.NONE, red := Kernel.nbe.NONE }])
    (hNewAcyc : match newVal with
      | .«Sort» l => l.val < arenaLen en.s.u.levels
      | .Neutral (.Var _ ty) sp => ty.val < en.s.vals.val.length ∧ sp.val < en.s.spines.val.length ∧ sp = 0#u32
      | _ => False)
    (hSorts : TableInv sorts' fun _ l v =>
      slotVal { en.s with vals := v', sorts := sorts', vars := vars' } v = some (.«Sort» l) ∧
      l.val < arenaLen en.s.u.levels)
    (hVars : TableInv vars' fun lvl ty v =>
      slotVal { en.s with vals := v', sorts := sorts', vars := vars' } v = some (.Neutral (.Var lvl ty) 0#u32) ∧
      ty.val < v.val) :
    PreservesEngine W en { en with s := { en.s with vals := v', sorts := sorts', vars := vars' } } := by
  let s' : Kernel.nbe.Store := { en.s with vals := v', sorts := sorts', vars := vars' }
  have hse : StoreExtends en.s s' := {
    uLevelsExt := ArenaExtends.refl _, valsLen := by simp [s', hv']
    valsSame := fun i hi => by simp [s', hv', List.getElem_append_left hi]
    envsLen := le_rfl, envsSame := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    frameValsLen := le_rfl, frameValsSame := fun _ _ => rfl
    spinesLen := le_rfl, spinesSame := fun _ _ => rfl
    spineArgsLen := le_rfl, spineArgsSame := fun _ _ => rfl
    listsLen := le_rfl, listsSame := fun _ _ => rfl
    substsLen := le_rfl, substsSame := fun _ _ => rfl
  }
  have hNoneEq : Kernel.nbe.NONE = NONE_U32 := UScalar.eq_of_val_eq (by unfold Kernel.nbe.NONE NONE_U32 core.num.U32.MAX; rfl)
  have hEnvBack : ∀ id k sub get, EnvDenotes s' id k sub get → EnvDenotes en.s id k sub get := by
    intro id k sub get hd; induction hd with
    | @root _ h1 h2 h3 h4 h5 h6 => exact .root (s := en.s) h1 h2 h3 h4 h5 h6
    | @cons _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 _ ih => exact .cons (s := en.s) h1 h2 h3 h4 h5 h6 h7 h8 ih
    | @dense _ h1 h2 h3 h4 h5 h6 => exact .dense (s := en.s) h1 h2 h3 h4 h5 h6
    | @sparse _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 _ ih => exact .sparse (s := en.s) h1 h2 h3 h4 h5 h6 h7 h8 ih
  have hCore' : StoreCore W s' := {
    uLevelsWF := hen.1.store.uLevelsWF, srcZeroLevel := hen.1.store.srcZeroLevel
    valsNonEmpty := ⟨by simp [s', hv'], by
      obtain ⟨h0, hv0⟩ := hen.1.store.valsNonEmpty; simpa [s', hv', List.getElem_append_left h0] using hv0⟩
    envsNonEmpty := hen.1.store.envsNonEmpty, listsNonEmpty := hen.1.store.listsNonEmpty
    spinesNonEmpty := hen.1.store.spinesNonEmpty
    acyclic := ⟨
      (fun i hi => by
        by_cases hlt : i < en.s.vals.val.length
        · have ha := hen.1.store.acyclic.1 i hlt
          simp only [s', hv', List.getElem_append_left hlt] at ha ⊢
          cases hvl : (en.s.vals.val[i]'hlt).val <;> simp only [hvl] at ha ⊢
          · cases ‹Kernel.nbe.Head› <;> exact ha
          · exact ⟨ha.1, fun k sub get hd => ha.2 k sub get (hEnvBack _ _ _ _ hd)⟩
          · exact ⟨ha.1, fun k sub get hd => ha.2 k sub get (hEnvBack _ _ _ _ hd)⟩
          · exact ⟨ha.1, ha.2.1, fun k sub get hd => ha.2.2 k sub get (hEnvBack _ _ _ _ hd)⟩
          · exact ha
          · trivial
        · have hiEq : i = en.s.vals.val.length := by simp [s', hv'] at hi; omega
          subst hiEq
          simp only [s', hv', List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
          cases newVal with
          | «Sort» _ => exact hNewAcyc
          | Neutral hd _ => cases hd with | Var _ _ => exact ⟨hNewAcyc.1, hNewAcyc.2.1⟩ | _ => exact hNewAcyc.elim
          | _ => exact hNewAcyc.elim),
      (fun e he => by obtain ⟨k, sub, get, hd⟩ := hen.1.store.acyclic.2.1 e he; exact ⟨k, sub, get, hd.mono hse⟩),
      (fun i hi => lt_of_lt_of_le (hen.1.store.acyclic.2.2.1 i hi) hse.valsLen),
      (fun i hi => lt_of_lt_of_le (hen.1.store.acyclic.2.2.2.1 i hi) hse.valsLen),
      (fun i hi => lt_of_lt_of_le (hen.1.store.acyclic.2.2.2.2 i hi) hse.valsLen)⟩
    envIndexInv := fun i hi hne => by
      obtain ⟨he, h1, h2, hfs, hp, hlen, hsub, hden⟩ := hen.1.store.envIndexInv i hi hne
      exact ⟨he, h1, h2, hfs, hp, hlen, hsub, fun k sub getP hd =>
        let ⟨getE, hdE, hg⟩ := hden k sub getP (hEnvBack _ _ _ _ hd); ⟨getE, hdE.mono hse, hg⟩⟩
    instsWF := hen.1.store.instsWF, scopesInv := hen.1.store.scopesInv
    sortsInv := hSorts, varsInv := hVars, importedInv := hen.1.store.importedInv
    propValInv := fun hne => slotVal_mono hse (hen.1.store.propValInv hne)
    substIdsInv := hen.1.store.substIdsInv
  }
  have hCaches' := cachesInv_mono_tables hen.1.store.toCachesInv hse rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl)
    (fun v hv hne => by
      by_cases hlt : v.val < en.s.vals.val.length
      · have h0 := hen.1.store.whnfOrDomainInv v hlt (by simpa [s', hv', List.getElem_append_left hlt] using hne)
        simp only [s', hv', List.getElem_append_left hlt] at h0 ⊢
        cases hvl : (en.s.vals.val[v.val]'hlt).val <;> simp only [hvl] at h0 ⊢
        all_goals try exact h0.mono hse
        all_goals trivial
      · have hvEq : v.val = en.s.vals.val.length := by simp [s', hv'] at hv; omega
        exact absurd (show (s'.vals.val[v.val]'hv).whnf_or_domain = NONE_U32 by simp [s', hv', hvEq, hNoneEq]) hne)
    (fun v hv h1 h2 => by
      by_cases hlt : v.val < en.s.vals.val.length
      · simpa [s', hv', List.getElem_append_left hlt] using
          (hen.1.store.redInv v hlt (by simpa [s', hv', List.getElem_append_left hlt] using h1)
            (by simpa [s', hv', List.getElem_append_left hlt] using h2)).mono hse
      · have hvEq : v.val = en.s.vals.val.length := by simp [s', hv'] at hv; omega
        exact absurd (show (s'.vals.val[v.val]'hv).red = NONE_U32 by simp [s', hv', hvEq, hNoneEq]) h1)
  have hSlice' : SliceStore W en.env s' := ⟨
    (fun i hi => by
      by_cases hlt : i < en.s.vals.val.length
      · have h0 := hen.2.1.1 i hlt; simp only [s', hv', List.getElem_append_left hlt] at h0 ⊢
        generalize (en.s.vals.val[i]'hlt).val = vv at h0 ⊢
        cases vv with
        | LamType _ _ _ =>
          refine ⟨h0.1, h0.2.1, h0.2.2.1, fun k sub get hd j u hj hli hg => ?_⟩
          obtain ⟨lvl, ty, hsv⟩ := h0.2.2.2 k sub get (hEnvBack _ _ _ _ hd) j u hj hli hg
          exact ⟨lvl, ty, slotVal_mono hse hsv⟩
        | Neutral hd _ => cases hd with | Const _ _ cl => cases cl <;> exact h0 | _ => exact h0
        | _ => exact h0
      · have hiEq : i = en.s.vals.val.length := by simp [s', hv'] at hi; omega
        subst hiEq
        simp only [s', hv', List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
        cases newVal with
        | «Sort» _ => trivial
        | Neutral hd _ => cases hd with | Var _ _ => exact hNewAcyc.2.2 | _ => exact hNewAcyc.elim
        | _ => exact hNewAcyc.elim),
    hen.2.1.2⟩
  exact ⟨⟨{ hen.1 with store := ⟨hCore', hCaches'⟩ }, hSlice', hen.2.2⟩,
    { EngineExtends.refl en with storeExt := hse }⟩

private theorem slotVal_append {s s' : Kernel.nbe.Store} {sl : Kernel.nbe.Slot} {v : U32} {val : Kernel.nbe.Val}
    (hv : s'.vals.val = s.vals.val ++ [sl]) (hs : slotVal s v = some val) : slotVal s' v = some val := by
  simp only [slotVal, hv] at hs ⊢
  cases hget : s.vals.val[v.val]? with
  | none => rw [hget] at hs; cases hs
  | some a =>
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    rw [List.getElem?_append_left hlt, hget]; rw [hget] at hs; exact hs

/-- Concrete `Engine.sort` on an engine with empty `sorts` table and `vals.len = 1`. -/
private theorem engine_sort_empty_witness {W : EvalWorld} {en : Kernel.nbe.Engine} {l : U32}
    (hen : SliceEngineWF W en) (hl : l.val < arenaLen en.s.u.levels) (hvals1 : en.s.vals.val.length = 1)
    (hsortsE : en.s.sorts.slots.val = []) (hsortsL : en.s.sorts.len = 0#usize)
    (hsortsLim : en.s.sorts.limit = 0#usize) :
    ∃ en',
      Kernel.nbe.Engine.sort en l = Result.ok (1#u32, en') ∧
      PreservesEngine W en en' ∧ (1#u32).val < en'.s.vals.val.length ∧
      slotVal en'.s 1#u32 = some (.«Sort» l) ∧
      en'.s.vals.val.length = 2 ∧ en'.s.envs = en.s.envs ∧ en'.s.u = en.s.u ∧
      en'.s.vars = en.s.vars ∧ en'.s.extended = en.s.extended ∧ en'.s.consts = en.s.consts := by
  let key : U64 := core.convert.num.FromU64U32.from l
  have hgetNone : Kernel.table.Table.get Kernel.nbe.V.Insts.CoreMarkerCopy
      Kernel.nbe.V.Insts.CoreDefaultDefault en.s.sorts key = Result.ok none := by
    unfold Kernel.table.Table.get; rw [hsortsL]; simp
  obtain ⟨v1, hv1, hv1Val⟩ := vec_push_exists en.s.vals
    { val := .«Sort» l, whnf_or_domain := Kernel.nbe.NONE, red := Kernel.nbe.NONE }
    (by have := usize_max_ge_10; omega)
  obtain ⟨sorts1, idx, kw, hkw, hins, _, _, _, _, hslot1, hother1⟩ :=
    table_insert_empty Kernel.nbe.V.Insts.CoreMarkerCopy Kernel.nbe.V.Insts.CoreDefaultDefault
      en.s.sorts key 1#u32 hsortsE hsortsL hsortsLim (by simp [Kernel.nbe.V.Insts.CoreMarkerCopy, Kernel.nbe.V.Insts.CoreCloneClone, Kernel.nbe.V.Insts.CoreCloneClone.clone])
  cases Result.ok_injective (hkw.symm.trans (table_words_u32 l))
  have hSlot1 : slotVal { en.s with vals := v1, sorts := sorts1 } 1#u32 = some (.«Sort» l) := by
    simp [slotVal, hv1Val, hvals1]
  have hP := preservesEngine_push_val hen (newVal := .«Sort» l) (sorts' := sorts1) (vars' := en.s.vars) hv1Val hl
    (fun i hi hne => by
      by_cases heq : i = idx.val
      · subst heq; rw [hslot1 hi]; simp only [slotKey1]; exact ⟨hSlot1, hl⟩
      · exact absurd (hother1 i hi heq) hne)
    (fun i hi hne =>
      let ⟨hs, hlt⟩ := hen.1.store.varsInv i hi hne
      ⟨slotVal_append (s := en.s) (s' := { en.s with vals := v1, sorts := sorts1 }) hv1Val hs, hlt⟩)
  refine ⟨{ en with s := { en.s with vals := v1, sorts := sorts1 } }, ?_, hP,
    by simp [hv1Val, hvals1], hSlot1, by simp [hv1Val, hvals1], rfl, rfl, rfl, rfl, rfl⟩
  unfold Kernel.nbe.Engine.sort
  have hlen1' : alloc.vec.Vec.len en.s.vals = 1#usize := vec_len_eq (by rw [hvals1]; rfl)
  have hid1 : Kernel.nbe.id 1#usize = Result.ok 1#u32 := nbe_id_eq 1#usize 1#u32 rfl (by decide)
  rw [lift, bind_ok, hgetNone, bind_ok]
  refine bind_step (m := Kernel.nbe.Engine.push en (.«Sort» l))
    (a := (1#u32, { en with s := { en.s with vals := v1 } })) (by
    unfold Kernel.nbe.Engine.push Kernel.nbe.Slot.new
    rw [hlen1']
    refine bind_step (m := Kernel.nbe.id 1#usize) hid1 ?_
    refine bind_step rfl ?_
    refine bind_step hv1 rfl) ?_
  refine bind_step hins rfl

/-! ### 3. Concrete Witnessed `example`s for ALL 8 Fields of `OutsideHelpers` -/

/-- **Witnesses 1 & 2 (`OutsideHelpers.tableInferInsert` and `OutsideHelpers.tableInferGet`):**
Concrete execution on `Table.default (V × U32)` with `pack 0#u32 0#u32`, `Table.insert`, and `Table.get`. -/
example :
    ∃ (tbl0 tbl1 : Kernel.table.Table (Kernel.nbe.V × U32)) (key : U64),
      Kernel.table.Table.Insts.CoreDefaultDefault.default (BuiltinCopy (Kernel.nbe.V × U32))
        (Kernel.Pair.Insts.CoreDefaultDefault Kernel.nbe.V.Insts.CoreDefaultDefault core.default.DefaultU32) = Result.ok tbl0 ∧
      Kernel.table.pack 0#u32 0#u32 = Result.ok key ∧
      Kernel.table.Table.insert (BuiltinCopy (Kernel.nbe.V × U32))
        (Kernel.Pair.Insts.CoreDefaultDefault Kernel.nbe.V.Insts.CoreDefaultDefault core.default.DefaultU32) tbl0 key (1#u32, 1#u32) = Result.ok tbl1 ∧
      Kernel.table.Table.get (BuiltinCopy (Kernel.nbe.V × U32))
        (Kernel.Pair.Insts.CoreDefaultDefault Kernel.nbe.V.Insts.CoreDefaultDefault core.default.DefaultU32) tbl1 key = Result.ok (some (1#u32, 1#u32)) ∧
      (∀ (i : Nat) (hi : i < tbl1.slots.val.length), let sl := tbl1.slots.val[i]'hi
        sl.key ≠ EMPTY_KEY →
          (slotKey0 sl = 0#u32 ∧ slotKey1 sl = 0#u32 ∧ sl.value = (1#u32, 1#u32)) ∨
          ∃ (j : Nat) (hj : j < tbl0.slots.val.length), let sl0 := tbl0.slots.val[j]'hj
            sl0.key ≠ EMPTY_KEY ∧ slotKey0 sl0 = slotKey0 sl ∧ slotKey1 sl0 = slotKey1 sl ∧ sl0.value = sl.value) ∧
      (∃ (i : Nat) (hi : i < tbl1.slots.val.length), let sl := tbl1.slots.val[i]'hi
        sl.key ≠ EMPTY_KEY ∧ slotKey0 sl = 0#u32 ∧ slotKey1 sl = 0#u32 ∧ sl.value = (1#u32, 1#u32)) := by
  let cI := BuiltinCopy (Kernel.nbe.V × U32)
  let dI := Kernel.Pair.Insts.CoreDefaultDefault Kernel.nbe.V.Insts.CoreDefaultDefault core.default.DefaultU32
  let tbl0 : Kernel.table.Table (Kernel.nbe.V × U32) :=
    { slots := alloc.vec.Vec.new _, len := 0#usize, limit := 0#usize, shift := 64#u32, filler := (0#u32, 0#u32) }
  have hdef : Kernel.table.Table.Insts.CoreDefaultDefault.default cI dI = Result.ok tbl0 := by
    unfold Kernel.table.Table.Insts.CoreDefaultDefault.default
    simp [dI, tbl0, Kernel.Pair.Insts.CoreDefaultDefault, Pair.Insts.CoreDefaultDefault.default,
      Kernel.nbe.V.Insts.CoreDefaultDefault, Kernel.nbe.V.Insts.CoreDefaultDefault.default, core.default.DefaultU32]; rfl
  obtain ⟨key, hpack, hwords⟩ := table_words_pack 0#u32 0#u32
  obtain ⟨tbl1, idx, kw, hkw, hins, hidxLt, hlen1, htlen1, hhome1, hslot1, hother1⟩ :=
    table_insert_empty cI dI tbl0 key (1#u32, 1#u32) rfl rfl rfl rfl
  cases Result.ok_injective (hwords.symm.trans hkw)
  have hkwNe : Array.make 2#usize (0#u32 :: 0#u32 :: []) ≠ EMPTY_KEY := by
    intro h; have := congrArg (fun a => a.val[0]!) h; simp [EMPTY_KEY, Array.make, core.num.U32.MAX, NONE_U32] at this
  have hget := table_get_single cI dI tbl1 key (1#u32, 1#u32) idx _ hwords hkwNe hidxLt hlen1 htlen1 hhome1 hslot1
  refine ⟨tbl0, tbl1, key, hdef, hpack, hins, hget, ?_, ?_⟩
  · intro i hi sl hne; dsimp only [sl] at hne ⊢; by_cases heq : i = idx.val
    · subst heq; left; rw [hslot1 hi]; exact ⟨by simp [slotKey0], by simp [slotKey1], rfl⟩
    · exact absurd (hother1 i hi heq) hne
  · refine ⟨idx.val, by omega, ?_, ?_, ?_, ?_⟩ <;> rw [hslot1 (by omega)]
    · exact hkwNe
    · simp [slotKey0]
    · simp [slotKey1]

/-- **Witness 3a (`OutsideHelpers.sort` at level `0#u32`):** -/
example (hExt : WitnessExtLaws) (env₀ : Kernel.env.Environment) (ctx₀ : Kernel.synthetic.Context) (hLive : ctx₀.live = false) :
    ∃ t₀ en₀ en₁,
      SliceEngineWF (EvalWorld.seed t₀) en₀ ∧
      Kernel.nbe.Engine.sort en₀ 0#u32 = Result.ok (1#u32, en₁) ∧
      PreservesEngine (EvalWorld.seed t₀) en₀ en₁ ∧
      (1#u32).val < en₁.s.vals.val.length ∧ slotVal en₁.s 1#u32 = some (.«Sort» 0#u32) := by
  obtain ⟨t₀, _, hnWF, hmWF, hnLen, hmLen, _, _, _, _, _, hlWF, _, _, _, hNL, hMWF⟩ := terms_new_wf hExt
  obtain ⟨_, en₀, _, _, hen₀, _, _, huLen, _, hvLen, _, hsE, hsL, hsLim, _⟩ :=
    engine_new_from_default hExt (env₀ := env₀) hLive hnWF hmWF (by rw [hnLen, hmLen]) hlWF hNL hMWF
  obtain ⟨en₁, hrun, hP, hlt, hslot, _⟩ := engine_sort_empty_witness (l := 0#u32) hen₀ (by change 0 < _; rw [huLen]; omega) hvLen hsE hsL hsLim
  exact ⟨t₀, en₀, en₁, hen₀, hrun, hP, hlt, hslot⟩

/-- **Witness 3b (`OutsideHelpers.sort` at level `1#u32` — explicitly testing fixed Objection 2!):** -/
example (hExt : WitnessExtLaws) (env₀ : Kernel.env.Environment) (ctx₀ : Kernel.synthetic.Context) (hLive : ctx₀.live = false) :
    ∃ t₀ en_u1 en_s1,
      SliceEngineWF (EvalWorld.seed t₀) en_u1 ∧ (1#u32).val < arenaLen en_u1.s.u.levels ∧
      Kernel.nbe.Engine.sort en_u1 1#u32 = Result.ok (1#u32, en_s1) ∧
      PreservesEngine (EvalWorld.seed t₀) en_u1 en_s1 ∧
      (1#u32).val < en_s1.s.vals.val.length ∧ slotVal en_s1.s 1#u32 = some (.«Sort» 1#u32) := by
  obtain ⟨t₀, _, hnWF, hmWF, hnLen, hmLen, _, _, _, _, _, hlWF, _, _, _, hNL, hMWF⟩ := terms_new_wf hExt
  obtain ⟨_, en₀, _, _, hen₀, _, _, huLen, _, hvLen, _, hsE, hsL, hsLim, _⟩ :=
    engine_new_from_default hExt (env₀ := env₀) hLive hnWF hmWF (by rw [hnLen, hmLen]) hlWF hNL hMWF
  have hltM : arenaLen en₀.s.u.levels < Usize.max := by have := usize_max_ge_10; omega
  obtain ⟨a1, ha1⟩ := arena_push_exists (a := en₀.s.u.levels) (.Succ 0#u32) hltM
  obtain ⟨ha1Mem, ha1Ext, ha1Len, ha1Cell1, ha1Other⟩ := arena_push_spec hen₀.1.store.uLevelsWF.mem (by omega) ha1
  rw [huLen] at ha1Len ha1Cell1 ha1Other
  have ha1WF : LevelArenaWF a1 := {
    mem := ha1Mem, zeroAt0 := ha1Ext 0 .Zero hen₀.1.store.uLevelsWF.zeroAt0
    earlier := fun i u hi => by
      by_cases h1 : i = 1
      · subst h1; rw [ha1Cell1] at hi; cases Option.some.inj hi; simp [UnivNodeEarlier]
      · rw [ha1Other i h1] at hi; exact hen₀.1.store.uLevelsWF.earlier i u hi
  }
  obtain ⟨_, hStore1, hSlice1⟩ := storeInv_with_u_ext (u' := { en₀.s.u with levels := a1 }) hen₀.1.store hen₀.2.1 ha1WF ha1Ext
  let en_u1 : Kernel.nbe.Engine := { en₀ with s := { en₀.s with u := { en₀.s.u with levels := a1 } } }
  have hen_u1 : SliceEngineWF (EvalWorld.seed t₀) en_u1 := ⟨{ hen₀.1 with store := hStore1 }, hSlice1, hen₀.2.2⟩
  obtain ⟨en_s1, hrun, hP, hlt, hslot, _⟩ := engine_sort_empty_witness (l := 1#u32) hen_u1 (by change 1 < arenaLen a1; omega) hvLen hsE hsL hsLim
  exact ⟨t₀, en_u1, en_s1, hen_u1, by change 1 < arenaLen a1; omega, hrun, hP, hlt, hslot⟩

/-- Concrete execution of `Terms.node t₀ (.«Sort» 0#u32)` on `t₀` from `Terms.new`. -/
private theorem terms_node_sort0_witness (hExt : WitnessExtLaws) :
    ∃ t₀ t₁ : Kernel.term.Terms,
      Kernel.term.Terms.new = Result.ok t₀ ∧
      Kernel.term.Terms.node t₀ (.«Sort» 0#u32) = Result.ok (0#u32, t₁) ∧
      TermsPrefixStable t₀ t₁ ∧ InMemoryArenaWF t₁.scope.nodes ∧ InMemoryArenaWF t₁.scope.meta ∧
      arenaLen t₁.scope.nodes = arenaLen t₁.scope.meta ∧ arenaLen t₁.scope.nodes = 1 ∧
      arenaCell t₁.scope.nodes 0 = some (.«Sort» 0#u32) ∧
      LevelArenaWF t₁.u.levels ∧ arenaCell t₁.u.levels 0 = some .Zero ∧
      NodesLevelsWF t₁ ∧ MetaWF ((EvalWorld.seed t₀).withArenas t₁) := by
  obtain ⟨t₀, ht₀, hnWF, hmWF, hnLen, hmLen, hnNone, hmNone, hb0, hhEq, hpNone, hlWF, hlLen, hlZero, _, _, _⟩ := terms_new_wf hExt
  have hmaxPos : 0 < Usize.max := by have := usize_max_ge_10; omega
  let m0 : Kernel.scope_backend.Meta :=
    { support_or_bound := 0#u64, short_bound := 0#u16, key_support := .Closed, free := 0#u32, polymorphic := false }
  obtain ⟨an1, han1⟩ := arena_push_exists (a := t₀.scope.nodes) (.«Sort» 0#u32) (by rw [hnLen]; exact hmaxPos)
  obtain ⟨am1, ham1⟩ := arena_push_exists (a := t₀.scope.meta) m0 (by rw [hmLen]; exact hmaxPos)
  obtain ⟨han1WF, han1Ext, han1Len, han1Cell0, han1Other⟩ := arena_push_spec hnWF (by rw [hnLen]; omega) han1
  obtain ⟨ham1WF, ham1Ext, ham1Len, ham1Cell0, ham1Other⟩ := arena_push_spec hmWF (by rw [hmLen]; omega) ham1
  rw [hnLen] at han1Len han1Cell0 han1Other; rw [hmLen] at ham1Len ham1Cell0 ham1Other
  obtain ⟨fp, hfp⟩ : ∃ fp, Kernel.verified_node_eq.fingerprint (.«Sort» 0#u32) = Result.ok fp := by
    unfold Kernel.verified_node_eq.fingerprint Kernel.verified_node_eq.mix_hint
    simp only [lift, bind_ok]; exact ⟨_, rfl⟩
  obtain ⟨it1, hit1, _⟩ := interner_insert_empty hExt
    Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
    Kernel.U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 (UScalar.cast .U32 fp) 0#u32
  have hthIns : Kernel.scope_backend.TermHints.insert t₀.scope.hints (UScalar.cast .U32 fp) 0#u32 =
      Result.ok { t₀.scope.hints with heads := it1 } := by
    unfold Kernel.scope_backend.TermHints.insert
    rw [hhEq, interner_get_empty, bind_ok, hit1, bind_ok]
  let t₁ : Kernel.term.Terms := { t₀ with scope := { t₀.scope with nodes := an1, «meta» := am1, hints := { t₀.scope.hints with heads := it1 } } }
  have hNodeRun : Kernel.term.Terms.node t₀ (.«Sort» 0#u32) = Result.ok (0#u32, t₁) := by
    unfold Kernel.term.Terms.node Kernel.scope_backend.Storage.construct
    rw [arena_len_eq (n := 1#usize) hlLen, bind_ok]
    have hlb : Kernel.verified_leaf_scope.levels_before (.«Sort» 0#u32) 1#usize = Result.ok true := by
      unfold Kernel.verified_leaf_scope.levels_before; simp [lift]
    have hpar : Kernel.verified_leaf_scope.parameters (.«Sort» 0#u32) t₀.u.levels = Result.ok false := by
      unfold Kernel.verified_leaf_scope.parameters Kernel.verified_level_scope.allowed
      simp only [lift, bind_ok, cast_usize_u32 0#u32 0#usize rfl, arena_try_get_zero hlZero]; rfl
    simp only [hlb, bind_ok, ↓reduceIte, hpar]
    unfold Kernel.scope_backend.Storage.node; rw [arena_len_eq (n := 0#usize) hnLen, bind_ok]
    have hcb : Kernel.verified_node_eq.children_before (.«Sort» 0#u32) 0#usize = Result.ok true := by
      unfold Kernel.verified_node_eq.children_before; simp [bind_ok]
    have hfh : Kernel.scope_backend.Storage.find_hinted t₀.scope fp true (.«Sort» 0#u32) false = Result.ok none := by
      unfold Kernel.scope_backend.Storage.find_hinted
      simp only [lift, bind_ok, ↓reduceIte, hhEq, interner_get_empty]
      rw [Kernel.scope_backend.Storage.find_hinted_loop0.eq_def]
      simp [hpNone, core.option.Option.as_ref]
    have hni : Kernel.scope_backend.next_index 0#usize = Result.ok (some 0#u32) := by
      unfold Kernel.scope_backend.next_index core.option.Option.filter
        Kernel.scope_backend.next_index.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32Bool
        Kernel.scope_backend.next_index.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32Bool.call_once
      simp [try_from_usize_u32 0#usize 0#u32 rfl, core.result.Result.ok, core.num.U32.MAX]; decide
    have hmo : Kernel.scope_backend.Storage.meta_of t₀.scope (.«Sort» 0#u32) false = Result.ok (some m0) := by
      unfold Kernel.scope_backend.Storage.meta_of Kernel.scope_backend.Meta.Insts.CoreDefaultDefault.default
        Kernel.scope_backend.KeySupport.Insts.CoreDefaultDefault.default core.default.DefaultBool.default
      simp only [bind_ok, m0, core.default.DefaultU64, core.default.DefaultU16, core.default.DefaultU32]; rfl
    simp only [hcb, bind_ok, ↓reduceIte, hfp, hb0, hfh, hni, hmo, han1, ham1,
      lift, hthIns, core.option.Option.expect, Result.ofOption]
    refine bind_step (m := Result.ok 0#u32) rfl (by simp only [t₁, hb0])
  have hNoLoose : ∀ e : U32, e.val = 0 → ∀ i, ¬ LooseIn (arenaCell an1) e i := fun e he i hli => by
    cases hli with
    | bound hn | appL hn _ | appR hn _ | lamDom hn _ | lamBody hn _ | piDom hn _ | piBody hn _
    | letTy hn _ | letVal hn _ | letBody hn _ | proj hn _ => rw [he, han1Cell0] at hn; cases hn
  have hM0 : ∀ (e : U32) m, arenaCell am1 e.val = some m → e.val = 0 ∧ m = m0 := fun e m hm => by
    by_cases he : e.val = 0
    · rw [he, ham1Cell0] at hm; exact ⟨he, (Option.some.inj hm).symm⟩
    · rw [ham1Other e.val he, hmNone] at hm; cases hm
  refine ⟨t₀, t₁, ht₀, hNodeRun, ⟨han1Ext, ham1Ext, ArenaExtends.refl _⟩, han1WF, ham1WF,
    by rw [han1Len, ham1Len], han1Len, han1Cell0, hlWF, hlZero, ?_, ?_⟩
  · refine ⟨fun i l h => ?_, fun i _ _ _ h => ?_⟩
    · by_cases hi : i = 0
      · subst hi; rw [han1Cell0] at h; cases Option.some.inj h; exact ⟨.Zero, hlZero⟩
      · rw [han1Other i hi, hnNone] at h; cases h
    · by_cases hi : i = 0
      · subst hi; rw [han1Cell0] at h; cases h
      · rw [han1Other i hi, hnNone] at h; cases h
  · refine ⟨fun e m hm k => ?_, fun e m hm hmax => ?_, fun e m hm => ?_, fun e m hm _ _ => ?_,
            fun e m hm _ hhf => ?_, fun e m hm _ => ?_⟩
    · obtain ⟨he, rfl⟩ := hM0 e m hm
      simp only [metaLoose, show (0#u16 : U16) ≠ core.num.U16.MAX by decide, ↓reduceIte]
      exact ⟨fun _ => Nat.zero_le _, fun _ i hli => absurd hli (hNoLoose e he i)⟩
    · obtain ⟨_, rfl⟩ := hM0 e m hm; cases hmax
    · obtain ⟨_, rfl⟩ := hM0 e m hm; simp [m0]
    · obtain ⟨he, rfl⟩ := hM0 e m hm
      exact ⟨fun i hli => absurd hli (hNoLoose e he i), fun i _ =>
        ⟨fun h => by simp [m0] at h, fun hli => absurd hli (hNoLoose e he i)⟩⟩
    · obtain ⟨he, _⟩ := hM0 e m hm
      dsimp only [EvalWorld.withArenas] at hhf
      cases hhf with
      | free hn | appL hn _ | appR hn _ | lamDom hn _ | lamBody hn _ | piDom hn _ | piBody hn _
      | letTy hn _ | letVal hn _ | letBody hn _ | proj hn _ => rw [he, han1Cell0] at hn; cases hn
    · obtain ⟨he, _⟩ := hM0 e m hm
      exact .sort (Eq.mp (congrArg (fun x => arenaCell an1 x = some (.«Sort» 0#u32)) he.symm) han1Cell0)
        (.zero (show ((EvalWorld.seed t₀).withArenas t₁).srcLevels (0#u32).val = some .Zero from hlZero))

/-- **Witness 4 (`OutsideHelpers.termsNode` — explicitly testing Objection 4!):** -/
example (hExt : WitnessExtLaws) :
    ∃ t₀ t₁ : Kernel.term.Terms,
      Kernel.term.Terms.new = Result.ok t₀ ∧
      Kernel.term.Terms.node t₀ (.«Sort» 0#u32) = Result.ok (0#u32, t₁) ∧
      TermsPrefixStable t₀ t₁ ∧ InMemoryArenaWF t₁.scope.nodes ∧ InMemoryArenaWF t₁.scope.meta ∧
      arenaLen t₁.scope.nodes = arenaLen t₁.scope.meta ∧
      LevelArenaWF t₁.u.levels ∧ NodesLevelsWF t₁ ∧ MetaWF ((EvalWorld.seed t₀).withArenas t₁) := by
  obtain ⟨t₀, t₁, ht₀, hrun, hps, hnWF, hmWF, hlen, _, _, hlWF, _, hNL, hMWF⟩ := terms_node_sort0_witness hExt
  exact ⟨t₀, t₁, ht₀, hrun, hps, hnWF, hmWF, hlen, hlWF, hNL, hMWF⟩

/-- **Witness 5 (`OutsideHelpers.termsSubstMany`):** -/
example (hExt : WitnessExtLaws) :
    ∃ t₁ : Kernel.term.Terms,
      Kernel.term.Terms.subst_many t₁ 0#u32 (Slice.from [] (by simp)) = Result.ok (0#u32, t₁) ∧
      TermsPrefixStable t₁ t₁ ∧ InMemoryArenaWF t₁.scope.nodes ∧ InMemoryArenaWF t₁.scope.meta ∧
      arenaLen t₁.scope.nodes = arenaLen t₁.scope.meta ∧
      LevelArenaWF t₁.u.levels ∧ NodesLevelsWF t₁ ∧ MetaWF ((EvalWorld.seed t₁).withArenas t₁) := by
  obtain ⟨_, t₁, _, _, _, hnWF, hmWF, hlen, _, _, hlWF, _, hNL, hMWF⟩ := terms_node_sort0_witness hExt
  have hrun : Kernel.term.Terms.subst_many t₁ 0#u32 (Slice.from [] (by simp)) = Result.ok (0#u32, t₁) := by
    unfold Kernel.term.Terms.subst_many Kernel.term.scope_adapter.many
      alloc.slice.Slice.to_vec Kernel.scope_backend.Storage.many
    have hlen0 : Slice.len (Slice.from ([] : List U32) (by simp)) = 0#usize :=
      UScalar.eq_of_val_eq (by simp [Slice.len, Slice.from_val])
    have hbind : ∀ {α β : Type} (a : α) (f : α → Result β), (Bind.bind (Result.ok a) f) = f a := fun _ _ => bind_ok _ _
    rw [hlen0]
    simp only [show (0#usize = 1#usize) = False from by decide, ↓reduceIte,
      empty_slice_clone_u32 (by simp), hbind, bind_ok, alloc.vec.Vec.is_empty, alloc.vec.Vec.val,
      Slice.from_val, List.isEmpty_nil, core.option.Option.expect, Result.ofOption]
    refine bind_step (m := Result.ok 0#u32) rfl rfl
  exact ⟨t₁, hrun, TermsPrefixStable.refl _, hnWF, hmWF, hlen, hlWF, hNL, hMWF⟩

/-- **Witness 6 (`OutsideHelpers.exportLevel` at level `0#u32`):** -/
example (hExt : WitnessExtLaws) (env₀ : Kernel.env.Environment) (ctx₀ : Kernel.synthetic.Context) (hLive : ctx₀.live = false) :
    ∃ t₀ en₀ en',
      SliceEngineWF (EvalWorld.seed t₀) en₀ ∧ (0#u32).val < arenaLen en₀.s.u.levels ∧
      Kernel.nbe.Engine.export_level en₀ 0#u32 = Result.ok (0#u32, en') ∧
      TermsPrefixStable en₀.t en'.t ∧ en'.env = en₀.env ∧ en'.d = en₀.d ∧
      SliceEngineWF ((EvalWorld.seed t₀).withArenas en'.t) en' ∧ StoreExtends en₀.s en'.s ∧
      ∃ u, arenaCell en'.t.u.levels (0#u32).val = some u := by
  obtain ⟨t₀, _, hnWF, hmWF, hnLen, hmLen, _, _, _, _, _, hlWF, _, _, hu0Lvl0, hNL, hMWF⟩ := terms_new_wf hExt
  obtain ⟨_, en₀, _, _, hen₀, htEq, _, huLen, huZero, _⟩ :=
    engine_new_from_default hExt (env₀ := env₀) hLive hnWF hmWF (by rw [hnLen, hmLen]) hlWF hNL hMWF
  have hLvl0 : Kernel.term.Terms.level en₀.t .Zero = Result.ok (0#u32, en₀.t) := by
    rw [htEq]; unfold Kernel.term.Terms.level; rw [hu0Lvl0, bind_ok]; rfl
  have hexp : Kernel.nbe.Engine.export_level en₀ 0#u32 = Result.ok (0#u32, en₀) := by
    rw [Kernel.nbe.Engine.export_level.eq_def]
    simp only [lift, bind_ok, cast_usize_u32 0#u32 0#usize rfl, arena_index_zero huZero, hLvl0]; rfl
  have hWself := EvalWorld.withArenas_self hen₀.1.arenaNodesAgree hen₀.1.arenaMetaAgree hen₀.1.srcLevelsAgree
  exact ⟨t₀, en₀, en₀, hen₀, by change 0 < _; rw [huLen]; omega, hexp, TermsPrefixStable.refl _, rfl, rfl,
    hWself.symm ▸ hen₀, StoreExtends.refl _, ⟨.Zero, (hen₀.1.srcLevelsAgree 0).trans hen₀.1.store.srcZeroLevel⟩⟩

/-- **Witness 7 (`OutsideHelpers.fresh`):** -/
example (hExt : WitnessExtLaws) (env₀ : Kernel.env.Environment) (ctx₀ : Kernel.synthetic.Context) (hLive : ctx₀.live = false) :
    ∃ t₀ en₁ en₂,
      SliceEngineWF (EvalWorld.seed t₀) en₁ ∧ (1#u32).val < en₁.s.vals.val.length ∧
      Kernel.nbe.Engine.fresh en₁ 0#u32 1#u32 = Result.ok (2#u32, en₂) ∧
      PreservesEngine (EvalWorld.seed t₀) en₁ en₂ ∧ (2#u32).val < en₂.s.vals.val.length ∧
      slotVal en₂.s 2#u32 = some (.Neutral (.Var 0#u32 1#u32) 0#u32) ∧ (1#u32).val < (2#u32).val := by
  obtain ⟨t₀, _, hnWF, hmWF, hnLen, hmLen, _, _, _, _, _, hlWF, _, _, _, hNL, hMWF⟩ := terms_new_wf hExt
  obtain ⟨_, en₀, _, _, hen₀, _, _, huLen, _, hvLen0, _, hsE, hsL, hsLim, hvarsE, hvarsL, hvarsLim, _⟩ :=
    engine_new_from_default hExt (env₀ := env₀) hLive hnWF hmWF (by rw [hnLen, hmLen]) hlWF hNL hMWF
  obtain ⟨en₁, _, hP1, hv1Lt, _, hvLen1, _, _, hvarsEq, _, _⟩ :=
    engine_sort_empty_witness (l := 0#u32) hen₀ (by change 0 < _; rw [huLen]; omega) hvLen0 hsE hsL hsLim
  obtain ⟨key, hpack, hwords⟩ := table_words_pack 0#u32 1#u32
  obtain ⟨vars1, idx, hprobe, hidxLt, hslots1, hlen1⟩ :=
    table_probe_empty Kernel.nbe.V.Insts.CoreMarkerCopy Kernel.nbe.V.Insts.CoreDefaultDefault
      en₁.s.vars key (hvarsEq ▸ hvarsE) (hvarsEq ▸ hvarsL) (hvarsEq ▸ hvarsLim)
      (by simp [Kernel.nbe.V.Insts.CoreCloneClone.clone])
  obtain ⟨v2, hv2, hv2Val⟩ := vec_push_exists en₁.s.vals
    { val := .Neutral (.Var 0#u32 1#u32) 0#u32, whnf_or_domain := Kernel.nbe.NONE, red := Kernel.nbe.NONE }
    (by have := usize_max_ge_10; omega)
  let vars2 : Kernel.table.Table Kernel.nbe.V :=
    { vars1 with slots := { slice := vars1.slots.slice.set idx { key := Array.make 2#usize (0#u32 :: 1#u32 :: []), value := 2#u32 } },
                 len := 1#usize }
  have hsetVal : vars2.slots.val = vars1.slots.val.set idx.val { key := Array.make 2#usize (0#u32 :: 1#u32 :: []), value := 2#u32 } :=
    Slice.set_val_eq vars1.slots.slice idx { key := Array.make 2#usize (0#u32 :: 1#u32 :: []), value := 2#u32 }
  have hlt1 : idx.val < vars1.slots.val.length := by rw [hslots1, List.length_replicate]; exact hidxLt
  have hinsAt : Kernel.table.Table.insert_at Kernel.nbe.V.Insts.CoreMarkerCopy
      Kernel.nbe.V.Insts.CoreDefaultDefault vars1 idx key 2#u32 = Result.ok vars2 := by
    unfold Kernel.table.Table.insert_at; rw [hwords, bind_ok]
    have hmut := vec_index_mut_eq (x := { key := Kernel.table.EMPTY, value := en₁.s.vars.filler }) hlt1
      (by simp only [hslots1, List.getElem_replicate])
    rw [hmut, bind_ok]
    refine bind_step (by rw [hlen1]; exact usize_add_eq 0#usize 1#usize 1#usize rfl) rfl
  have hEmptyEq : Kernel.table.EMPTY = EMPTY_KEY := by unfold Kernel.table.EMPTY EMPTY_KEY core.num.U32.MAX; rfl
  have hSlot2 : slotVal { en₁.s with vals := v2, vars := vars2 } 2#u32 = some (.Neutral (.Var 0#u32 1#u32) 0#u32) := by
    simp [slotVal, hv2Val, hvLen1]
  have hP2 := preservesEngine_push_val hP1.1 (newVal := .Neutral (.Var 0#u32 1#u32) 0#u32)
    (sorts' := en₁.s.sorts) (vars' := vars2) hv2Val ⟨hv1Lt, hP1.1.1.store.spinesNonEmpty.1, rfl⟩
    (fun i hi hne =>
      let ⟨hs, hl⟩ := hP1.1.1.store.sortsInv i hi hne
      ⟨slotVal_append (s := en₁.s) (s' := { en₁.s with vals := v2, vars := vars2 }) hv2Val hs, hl⟩)
    (fun i hi hne => by
      by_cases heq : i = idx.val
      · subst heq
        have hget : vars2.slots.val[idx.val]'hi = { key := Array.make 2#usize (0#u32 :: 1#u32 :: []), value := 2#u32 } := by
          simp only [hsetVal, List.getElem_set_self]
        rw [hget]; simp only [slotKey0, slotKey1, Array.make]; exact ⟨hSlot2, by decide⟩
      · exact absurd (show (vars2.slots.val[i]'hi).key = EMPTY_KEY by
          have hget : vars2.slots.val[i]'hi = { key := Kernel.table.EMPTY, value := en₁.s.vars.filler } := by
            simp only [hsetVal, List.getElem_set_ne (Ne.symm heq), hslots1, List.getElem_replicate]
          rw [hget]; exact hEmptyEq) hne)
  refine ⟨t₀, en₁, { en₁ with s := { en₁.s with vals := v2, vars := vars2 } }, hP1.1, hv1Lt, ?_,
    hP2, by simp [hv2Val, hvLen1], hSlot2, by decide⟩
  unfold Kernel.nbe.Engine.fresh
  have hlen2' : alloc.vec.Vec.len en₁.s.vals = 2#usize := vec_len_eq (by rw [hvLen1]; rfl)
  have hid2 : Kernel.nbe.id 2#usize = Result.ok 2#u32 := nbe_id_eq 2#usize 2#u32 rfl (by decide)
  rw [hpack, bind_ok, hprobe, bind_ok]
  refine bind_step (m := Kernel.nbe.Engine.push { en₁ with s := { en₁.s with vars := vars1 } } (.Neutral (.Var 0#u32 1#u32) 0#u32))
    (a := (2#u32, { en₁ with s := { en₁.s with vals := v2, vars := vars1 } })) (by
    unfold Kernel.nbe.Engine.push Kernel.nbe.Slot.new
    rw [hlen2']
    refine bind_step (m := Kernel.nbe.id 2#usize) hid2 ?_
    refine bind_step rfl ?_
    refine bind_step hv2 rfl) ?_
  refine bind_step hinsAt rfl

/-- **Witness 8 (`OutsideHelpers.extend` — including signed 4-shape `EnvIndexInv` exclusion):** -/
example (hExt : WitnessExtLaws) (env₀ : Kernel.env.Environment) (ctx₀ : Kernel.synthetic.Context) (hLive : ctx₀.live = false) :
    ∃ t₀ en₁ en₂,
      SliceEngineWF (EvalWorld.seed t₀) en₁ ∧
      ROOT_ENV.val < en₁.s.envs.val.length ∧ (1#u32).val < en₁.s.vals.val.length ∧
      Kernel.nbe.Engine.extend en₁ ROOT_ENV 1#u32 = Result.ok (1#u32, en₂) ∧
      PreservesEngine (EvalWorld.seed t₀) en₁ en₂ ∧ (1#u32).val < en₂.s.envs.val.length ∧
      ∀ k sub get, EnvDenotes en₂.s ROOT_ENV k sub get →
        EnvDenotes en₂.s 1#u32 (k + 1) sub (extendGet get 1#u32) := by
  obtain ⟨t₀, _, hnWF, hmWF, hnLen, hmLen, _, _, _, _, _, hlWF, _, _, _, hNL, hMWF⟩ := terms_new_wf hExt
  obtain ⟨_, en₀, _, _, hen₀, _, _, huLen, _, hvLen0, henvsLen0, hsE, hsL, hsLim,
    _, _, _, hextE, hextL, hextLim, hextM, hconstsE, _⟩ :=
    engine_new_from_default hExt (env₀ := env₀) hLive hnWF hmWF (by rw [hnLen, hmLen]) hlWF hNL hMWF
  obtain ⟨en₁, _, hP1, hv1Lt, _, _, henvsEq, _, _, hextEq, hconstsEq⟩ :=
    engine_sort_empty_witness (l := 0#u32) hen₀ (by change 0 < _; rw [huLen]; omega) hvLen0 hsE hsL hsLim
  have henvsLen1 : en₁.s.envs.val.length = 1 := henvsEq ▸ henvsLen0
  have hext1E : en₁.s.extended.slots.val = [] := hextEq ▸ hextE
  have hext1L : en₁.s.extended.len = 0#usize := hextEq ▸ hextL
  have hext1Lim : en₁.s.extended.limit = 0#usize := hextEq ▸ hextLim
  have hext1M : en₁.s.extended.id_mask = 0#u32 := hextEq ▸ hextM
  have hconsts1E : en₁.s.consts.slots.val = [] := hconstsEq ▸ hconstsE
  have hNoneEq : Kernel.nbe.NONE = NONE_U32 := UScalar.eq_of_val_eq (by unfold Kernel.nbe.NONE NONE_U32 core.num.U32.MAX; rfl)
  obtain ⟨h, hh⟩ : ∃ h : U32, Kernel.nbe.binding_hash ROOT_ENV 1#u32 = Result.ok h := by
    unfold Kernel.nbe.binding_hash
    obtain ⟨pk, hpk, _⟩ := table_words_pack ROOT_ENV 1#u32
    obtain ⟨hi, hhi, _⟩ := wp_eq_ok (UScalar.ShiftRight_IScalar_spec (core.num.U64.wrapping_mul pk 11400714819323198485#u64) 32#i32 (by decide) (by decide))
    rw [hpk, bind_ok, lift, bind_ok, hhi, bind_ok]; exact ⟨_, rfl⟩
  have hGrow : ∃ ex1 : Kernel.nbe.env_index.EnvIndex,
      Kernel.nbe.env_index.EnvIndex.grow Kernel.nbe.Engine.extend.closure_1.Insts.CoreOpsFunctionFnTupleEnvIdU32
        en₁.s.extended en₁.s.envs = Result.ok ex1 ∧
      ex1.slots.val = List.replicate 1024 0#u32 ∧ ex1.len = 0#usize ∧ ex1.id_mask = 16777215#u32 := by
    unfold Kernel.nbe.env_index.EnvIndex.grow
    have hl0 : alloc.vec.Vec.len en₁.s.extended.slots = 0#usize := UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.len, hext1E])
    obtain ⟨v1, hv1, hv1Val⟩ := from_elem_exists core.clone.CloneU32 0#u32 1024#usize rfl
    refine ⟨{ en₁.s.extended with slots := v1, limit := 784#usize, id_mask := 16777215#u32 }, ?_, hv1Val, hext1L, rfl⟩
    rw [hl0, hext1M]; have h20 : (2#usize) * 0#usize = Result.ok 0#usize := usize_mul_eq 2#usize 0#usize 0#usize rfl
    have hd64 : (1024#usize) / 64#usize = Result.ok 16#usize := usize_div_eq 1024#usize 64#usize 16#usize (by decide) rfl
    have hm49 : (16#usize) * 49#usize = Result.ok 784#usize := usize_mul_eq 16#usize 49#usize 784#usize rfl
    have hsub : (1024#usize) - 1#usize = Result.ok 1023#usize := usize_sub_eq 1024#usize 1#usize 1023#usize (by decide) rfl
    simp only [h20, bind_ok, lift, core.cmp.impls.OrdUsize.max,
      show (1024#usize < 0#usize) = False from by decide, ↓reduceIte, hv1, core.mem.replace,
      hd64, hm49, hsub, alloc.vec.IntoIteratorVec.into_iter]
    refine bind_step (m := Result.ok en₁.s.extended.slots) rfl ?_
    rw [show (0#u32 ||| 16777215#u32) = 16777215#u32 from rfl]
    have hgl := Kernel.nbe.env_index.EnvIndex.grow_loop0.eq_def
      Kernel.nbe.Engine.extend.closure_1.Insts.CoreOpsFunctionFnTupleEnvIdU32
      en₁.s.extended.slots
      { slots := v1, len := en₁.s.extended.len, limit := 784#usize, id_mask := 16777215#u32 }
      en₁.s.envs 1023#usize
    have hnext : alloc.vec.into_iter.IteratorIntoIter.next en₁.s.extended.slots = Result.ok (none, en₁.s.extended.slots) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rfl
      · rename_i h; rw [hext1E] at h; cases h
    rw [hgl]; refine bind_step hnext rfl
  obtain ⟨ex1, hgrowEq, hex1Slots, hex1Len, hex1Mask⟩ := hGrow
  let idx : Usize := UScalar.cast .Usize h &&& 1023#usize
  have hidxLt : idx.val < 1024 := by
    have h1023 : (1023#usize).val = 1023 := rfl
    have hlt : (UScalar.cast .Usize h).val &&& 1023 ≤ 1023 := Nat.and_le_right
    change ((UScalar.cast .Usize h).bv &&& (1023#usize).bv).toNat < 1024
    rw [BitVec.toNat_and]; change (UScalar.cast .Usize h).val &&& (1023#usize).val < 1024
    rw [h1023]; omega
  have hProbe : Kernel.nbe.env_index.EnvIndex.probe
      Kernel.nbe.Engine.extend.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool
      Kernel.nbe.Engine.extend.closure_1.Insts.CoreOpsFunctionFnTupleEnvIdU32
      en₁.s.extended h (en₁.s.envs, ROOT_ENV, 1#u32) en₁.s.envs = Result.ok (.Vacant idx, ex1) := by
    unfold Kernel.nbe.env_index.EnvIndex.probe
    rw [hext1L, hext1Lim]; simp only [le_refl, ↓reduceIte, hgrowEq, bind_ok]
    have hlen1024 : alloc.vec.Vec.len ex1.slots = 1024#usize := vec_len_eq (by rw [hex1Slots, List.length_replicate]; rfl)
    have hsub : (1024#usize) - 1#usize = Result.ok 1023#usize := usize_sub_eq 1024#usize 1#usize 1023#usize (by decide) rfl
    rw [hlen1024, hsub, bind_ok]
    simp only [lift, bind_ok]
    have hstep := Kernel.nbe.env_index.EnvIndex.probe_loop.eq_def
      Kernel.nbe.Engine.extend.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool
      ex1 h (en₁.s.envs, ROOT_ENV, 1#u32) 1023#usize (h &&& ~~~ex1.id_mask) idx
    rw [show UScalar.cast .Usize h &&& 1023#usize = idx from rfl, hstep]
    have hlt : idx.val < ex1.slots.val.length := by rw [hex1Slots, List.length_replicate]; exact hidxLt
    have hget0 := vec_index_eq (x := 0#u32) hlt (by simp only [hex1Slots, List.getElem_replicate])
    rw [hget0, bind_ok]; simp
  let newNd : Kernel.nbe.EnvNode :=
    { parent := ROOT_ENV, value := 1#u32, len := 1#u32, subst := Kernel.nbe.NONE,
      frame_start := Kernel.nbe.NONE, base := ROOT_ENV, presence := 1#u64,
      pruned := Kernel.nbe.ROOT, pruned_before := Kernel.nbe.ROOT }
  obtain ⟨envs1, henvs1, henvs1Val⟩ := vec_push_exists en₁.s.envs newNd (by have := usize_max_ge_10; omega)
  let word1 : U32 := 1#u32 ||| (h &&& ~~~16777215#u32)
  let ex2 : Kernel.nbe.env_index.EnvIndex := { ex1 with slots := { slice := ex1.slots.slice.set idx word1 }, len := 1#usize }
  have hsetEx : ex2.slots.val = ex1.slots.val.set idx.val word1 := Slice.set_val_eq ex1.slots.slice idx word1
  have hinsEx : Kernel.nbe.env_index.EnvIndex.insert_at ex1 idx h 1#u32 = Result.ok ex2 := by
    unfold Kernel.nbe.env_index.EnvIndex.insert_at
    rw [hex1Mask]; simp only [show (1#u32 > 16777215#u32) = False from by decide, ↓reduceIte, lift, bind_ok]
    have hlt : idx.val < ex1.slots.val.length := by rw [hex1Slots, List.length_replicate]; exact hidxLt
    have hmut := vec_index_mut_eq (x := 0#u32) hlt (by simp only [hex1Slots, List.getElem_replicate])
    rw [hmut, bind_ok]
    refine bind_step (by rw [hex1Len]; exact usize_add_eq 0#usize 1#usize 1#usize rfl) (by simp only [ex2, hex1Mask, word1])
  let s' : Kernel.nbe.Store := { en₁.s with envs := envs1, extended := ex2 }
  have hse : StoreExtends en₁.s s' := {
    uLevelsExt := ArenaExtends.refl _, valsLen := le_rfl, valsSame := fun _ _ => rfl
    envsLen := by simp [s', henvs1Val]
    envsSame := fun i hi => by simp [s', henvs1Val, List.getElem_append_left hi]
    frameValsLen := le_rfl, frameValsSame := fun _ _ => rfl
    spinesLen := le_rfl, spinesSame := fun _ _ => rfl
    spineArgsLen := le_rfl, spineArgsSame := fun _ _ => rfl
    listsLen := le_rfl, listsSame := fun _ _ => rfl
    substsLen := le_rfl, substsSame := fun _ _ => rfl
  }
  have hRootNd := hP1.1.1.store.envsNonEmpty
  have h0Den1 : EnvDenotes en₁.s ROOT_ENV 0 NONE_U32 (fun _ => none) := EnvDenotes.ofRoot hP1.1.1.store.toStoreCore
  have h0Den' : EnvDenotes s' ROOT_ENV 0 NONE_U32 (fun _ => none) := h0Den1.mono hse
  have hEnv1Den : EnvDenotes s' 1#u32 1 NONE_U32 (extendGet (fun _ => none) 1#u32) := by
    obtain ⟨h0lt, hr⟩ := hRootNd
    have h1lt : (1#u32).val < s'.envs.val.length := by simp [s', henvs1Val, henvsLen1]
    have hp1 : (s'.envs.val[(1#u32).val]'h1lt).parent.val < s'.envs.val.length := by
      simp [s', henvs1Val, henvsLen1, newNd, ROOT_ENV]
    simpa [s', henvs1Val, henvsLen1, newNd] using EnvDenotes.cons (s := s') (id := 1#u32) (k := 0)
      (sub := NONE_U32) (getP := fun _ => none) h1lt hp1
      (by simp [s', henvs1Val, henvsLen1, newNd, ROOT_ENV])
      (by simp [s', henvs1Val, henvsLen1, newNd, hNoneEq])
      (by simp [s', henvs1Val, henvsLen1, newNd])
      (by simp [s', henvs1Val, henvsLen1, newNd, hNoneEq])
      (by simp [s', henvs1Val, henvsLen1, newNd, ROOT_ENV, List.getElem_append_left h0lt, hr.2.2.1])
      (by simp [s', henvs1Val, henvsLen1, newNd, ROOT_ENV, List.getElem_append_left h0lt, hr.2.2.2.2.2.2])
      (by simpa [s', henvs1Val, henvsLen1, newNd] using h0Den')
  have hWordMask : word1 &&& 16777215#u32 = 1#u32 := by
    apply u32_eq_of_bv
    have h1 : u32bv 1#u32 = 1#32 := rfl
    have hm : u32bv 16777215#u32 = 16777215#32 := rfl
    change ((u32bv 1#u32 ||| (u32bv h &&& ~~~(u32bv 16777215#u32))) &&& u32bv 16777215#u32) = u32bv 1#u32
    rw [h1, hm]; bv_decide
  have hExtRun : Kernel.nbe.Engine.extend en₁ ROOT_ENV 1#u32 = Result.ok (1#u32, { en₁ with s := s' }) := by
    unfold Kernel.nbe.Engine.extend; rw [hh, bind_ok, hProbe, bind_ok]
    obtain ⟨h0lt, hr⟩ := hRootNd
    have hgetR := vec_index_eq (idx := 0#usize) (x := en₁.s.envs.val[0]'h0lt) h0lt rfl
    have hcast0 : (UScalar.cast .Usize ROOT_ENV : Usize) = 0#usize := cast_usize_u32 ROOT_ENV 0#usize rfl
    have hlen1' : alloc.vec.Vec.len en₁.s.envs = 1#usize := vec_len_eq (by rw [henvsLen1]; rfl)
    have hid1 : Kernel.nbe.id 1#usize = Result.ok 1#u32 := nbe_id_eq 1#usize 1#u32 rfl (by decide)
    have hshl : (0#u64 <<< 1#i32 : Result U64) = Result.ok 0#u64 := rfl
    have hadd1 : (0#u32 + 1#u32 : Result U32) = Result.ok 1#u32 := rfl
    have hsub0 : (0#u32 - 0#u32 : Result U32) = Result.ok 0#u32 := rfl
    have hEqNew : { en₁.s.envs.val[0]'h0lt with
        parent := ROOT_ENV, value := 1#u32, len := 1#u32, frame_start := Kernel.nbe.NONE,
        base := ROOT_ENV, presence := 1#u64, pruned := Kernel.nbe.ROOT, pruned_before := Kernel.nbe.ROOT } = newNd := by
      cases hrS : en₁.s.envs.val[0]'h0lt; simp only [hrS] at hr; simp [newNd, hr.2.2.2.1, hNoneEq]
    refine bind_step (m := lift (UScalar.cast .Usize ROOT_ENV)) (a := 0#usize) (by rw [lift, hcast0]) ?_
    refine bind_step hgetR ?_
    refine bind_step (a := ROOT_ENV) (by
      simp only [hr.2.2.2.2.1, hr.2.2.1, show (NONE_U32 != Kernel.nbe.NONE) = false from by rw [hNoneEq]; rfl,
        Bool.false_eq_true, ↓reduceIte]) ?_
    refine bind_step (a := 0#usize) (by rw [lift, hcast0]) ?_
    refine bind_step hgetR ?_
    refine bind_step (a := 0#u32) (by rw [hr.2.2.1]; exact hsub0) ?_
    refine bind_step (a := 1#u32) (by rw [hlen1']; exact hid1) ?_
    simp only [show ((0#u32) >= 63#u32) = False from by decide, ↓reduceIte]
    refine bind_step (a := 1#u32) (by rw [hr.2.2.1]; exact hadd1) ?_
    refine bind_step (a := 0#u64) (by rw [hr.2.2.2.2.2.2]; exact hshl) ?_
    refine bind_step (a := 1#u64) (by rw [lift]; rfl) ?_
    refine bind_step (a := envs1) (by rw [hEqNew]; exact henvs1) ?_
    refine bind_step hinsEx rfl
  have hEnvBack : ∀ id k sub get, id.val < en₁.s.envs.val.length → EnvDenotes s' id k sub get → EnvDenotes en₁.s id k sub get := by
    intro id k sub get hlt hd
    have hid0 : id = ROOT_ENV := UScalar.eq_of_val_eq (by rw [henvsLen1] at hlt; simp [ROOT_ENV]; omega)
    subst hid0; obtain ⟨rfl, rfl, rfl⟩ := EnvDenotes.functional h0Den' hd; exact h0Den1
  have hCore' : StoreCore (EvalWorld.seed t₀) s' := {
    uLevelsWF := hP1.1.1.store.uLevelsWF, srcZeroLevel := hP1.1.1.store.srcZeroLevel
    valsNonEmpty := hP1.1.1.store.valsNonEmpty
    envsNonEmpty := ⟨by simp [s', henvs1Val, henvsLen1], by
      obtain ⟨h0, hr⟩ := hRootNd; simpa [s', henvs1Val, List.getElem_append_left h0] using hr⟩
    listsNonEmpty := hP1.1.1.store.listsNonEmpty, spinesNonEmpty := hP1.1.1.store.spinesNonEmpty
    acyclic := ⟨
      (fun i hi => by
        have ha := hP1.1.1.store.acyclic.1 i hi
        dsimp only [s']
        cases hvl : (en₁.s.vals.val[i]'hi).val <;> simp only [hvl] at ha ⊢
        · cases ‹Kernel.nbe.Head› <;> exact ha
        · exact ⟨lt_of_lt_of_le ha.1 hse.envsLen, fun k sub get hd => ha.2 k sub get (hEnvBack _ _ _ _ ha.1 hd)⟩
        · exact ⟨lt_of_lt_of_le ha.1 hse.envsLen, fun k sub get hd => ha.2 k sub get (hEnvBack _ _ _ _ ha.1 hd)⟩
        · exact ⟨ha.1, lt_of_lt_of_le ha.2.1 hse.envsLen, fun k sub get hd => ha.2.2 k sub get (hEnvBack _ _ _ _ ha.2.1 hd)⟩
        · exact ha
        · trivial),
      (fun e he => by
        by_cases hlt : e.val < en₁.s.envs.val.length
        · obtain ⟨k, sub, get, hd⟩ := hP1.1.1.store.acyclic.2.1 e hlt; exact ⟨k, sub, get, hd.mono hse⟩
        · have he1 : e = 1#u32 := UScalar.eq_of_val_eq (by
            have h1 : e.val < 2 := by simpa [s', henvs1Val, henvsLen1] using he
            change e.val = 1; omega)
          subst he1; exact ⟨1, NONE_U32, extendGet (fun _ => none) 1#u32, hEnv1Den⟩),
      (fun i hi => by
        by_cases hlt : i < en₁.s.envs.val.length
        · simpa [s', henvs1Val, List.getElem_append_left hlt] using hP1.1.1.store.acyclic.2.2.1 i hlt
        · have hi1 : i = 1 := by simp [s', henvs1Val, henvsLen1] at hi; omega
          subst hi1; simpa [s', henvs1Val, henvsLen1, newNd] using hv1Lt),
      hP1.1.1.store.acyclic.2.2.2.1, hP1.1.1.store.acyclic.2.2.2.2⟩
    envIndexInv := fun i hi hne => by
      by_cases heq : i = idx.val
      · subst heq
        have hlt1 : idx.val < ex1.slots.val.length := by rw [hex1Slots, List.length_replicate]; exact hidxLt
        have hget : ex2.slots.val[idx.val]'hi = word1 := by simp only [hsetEx, List.getElem_set_self]
        dsimp only [s']; rw [hget, hex1Mask, hWordMask]
        obtain ⟨h0lt, hr⟩ := hRootNd
        refine ⟨by simp [henvs1Val, henvsLen1], by decide,
          by simp [henvs1Val, henvsLen1, newNd, ROOT_ENV],
          Or.inl (by simp [henvs1Val, henvsLen1, newNd, hNoneEq]),
          by simp [henvs1Val, henvsLen1, newNd, ROOT_ENV],
          by simp [henvs1Val, henvsLen1, newNd, ROOT_ENV, List.getElem_append_left h0lt, hr.2.2.1],
          by simp [henvs1Val, henvsLen1, newNd, ROOT_ENV, List.getElem_append_left h0lt, hr.2.2.2.1, hNoneEq],
          fun k sub getP hd => ?_⟩
        have hpEq : (envs1.val[(1#u32).val]'(by simp [henvs1Val, henvsLen1])).parent = ROOT_ENV := by
          simp [henvs1Val, henvsLen1, newNd]
        rw [hpEq] at hd
        obtain ⟨rfl, rfl, rfl⟩ := EnvDenotes.functional h0Den' hd
        exact ⟨extendGet (fun _ => none) 1#u32, hEnv1Den, fun _ _ => by simp [henvs1Val, henvsLen1, newNd]⟩
      · have hget : ex2.slots.val[i]'hi = 0#u32 := by
          simp only [hsetEx, List.getElem_set_ne (Ne.symm heq), hex1Slots, List.getElem_replicate]
        exact absurd (congrArg UScalar.val hget) hne
    instsWF := hP1.1.1.store.instsWF, scopesInv := hP1.1.1.store.scopesInv
    sortsInv := hP1.1.1.store.sortsInv, varsInv := hP1.1.1.store.varsInv
    importedInv := hP1.1.1.store.importedInv, propValInv := hP1.1.1.store.propValInv
    substIdsInv := fun i hi hne =>
      let ⟨h1, h2, h3, h4⟩ := hP1.1.1.store.substIdsInv i hi hne; ⟨h1, h2, h3, lt_of_lt_of_le h4 hse.envsLen⟩
  }
  have hCaches' := cachesInv_mono_tables hP1.1.1.store.toCachesInv hse rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Or.inr hconsts1E)
    (fun v hv hne => by
      have h0 := hP1.1.1.store.whnfOrDomainInv v hv hne
      cases hvl : (en₁.s.vals.val[v.val]'hv).val <;> simp only [hvl] at h0 ⊢
      all_goals try exact h0.mono hse
      all_goals trivial)
    (fun v hv h1 h2 => (hP1.1.1.store.redInv v hv h1 h2).mono hse)
  have hSlice' : SliceStore (EvalWorld.seed t₀) en₁.env s' := ⟨
    (fun i hi => by
      have h0 := hP1.1.2.1.1 i hi
      have ha := hP1.1.1.store.acyclic.1 i hi
      dsimp only [s']
      generalize (en₁.s.vals.val[i]'hi).val = vv at h0 ha ⊢
      cases vv with
      | LamType _ _ _ =>
        exact ⟨h0.1, h0.2.1, h0.2.2.1, fun k sub get hd => h0.2.2.2 k sub get (hEnvBack _ _ _ _ ha.2.1 hd)⟩
      | Neutral hd _ => cases hd with | Const _ _ cl => cases cl <;> exact h0 | _ => exact h0
      | _ => exact h0),
    (fun i hi => by
      by_cases hlt : i < en₁.s.envs.val.length
      · simpa [s', henvs1Val, List.getElem_append_left hlt] using hP1.1.2.1.2 i hlt
      · have hi1 : i = 1 := by simp [s', henvs1Val, henvsLen1] at hi; omega
        subst hi1; simp [s', henvs1Val, henvsLen1, newNd, hNoneEq])⟩
  refine ⟨t₀, en₁, { en₁ with s := s' }, hP1.1, by change 0 < _; omega, hv1Lt, hExtRun,
    ⟨⟨{ hP1.1.1 with store := ⟨hCore', hCaches'⟩ }, hSlice', hP1.1.2.2⟩,
     { EngineExtends.refl en₁ with storeExt := hse }⟩,
    by simp [s', henvs1Val, henvsLen1], fun k sub get hd => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := EnvDenotes.functional h0Den' hd; exact hEnv1Den

/-! ### 4. Concrete Witnessed `example`s for Unproved `StepOneContract` Obligations (`Sort 0`) -/

/-- **StepOneContract Witnesses (`eval_leaf`, `whnf`, `sort_level`, `conv_types` on `Sort 0`):** -/
example (hExt : WitnessExtLaws) (env₀ : Kernel.env.Environment) (ctx₀ : Kernel.synthetic.Context) (hLive : ctx₀.live = false) :
    ∃ t₁ en_t1 en_ev,
      let W₁ := EvalWorld.seed t₁
      SliceEngineWF W₁ en_t1 ∧
      Kernel.nbe.Engine.eval_leaf en_t1 ROOT_ENV 0#u32 = Result.ok (.Ok 1#u32, en_ev) ∧
      PreservesEngine W₁ en_t1 en_ev ∧ EvalPost W₁ en_ev.s ROOT_ENV 0#u32 1#u32 ∧
      Kernel.nbe.Engine.whnf en_ev 1#u32 = Result.ok (.Ok 1#u32, en_ev) ∧ WhnfPost W₁ en_ev.s 1#u32 1#u32 ∧
      Kernel.nbe.Engine.sort_level en_ev 1#u32 = Result.ok (.Ok 0#u32, en_ev) ∧ SortLevelPost W₁ en_ev.s 1#u32 0#u32 ∧
      Kernel.nbe.Engine.conv_types en_ev 1#u32 1#u32 = Result.ok (.Ok true, en_ev) ∧ StrongConvPost W₁ en_ev.s 1#u32 1#u32 := by
  obtain ⟨_, t₁, _, _, _, hnWF, hmWF, hlen, _, hnCell0, hlWF, hlZero, hNL, hMWF⟩ := terms_node_sort0_witness hExt
  obtain ⟨_, en_t1, _, _, hen_t1, htEq, hndVal, huLen, _, hvLen, _, hsE, hsL, hsLim,
    _, _, _, _, _, _, _, _, hpropV⟩ :=
    engine_new_from_default hExt (env₀ := env₀) hLive hnWF hmWF hlen hlWF hNL hMWF
  obtain ⟨en_s0, hsort0, hPs0, hv1Lt, hSlot1, _, _, hsuEq, _⟩ :=
    engine_sort_empty_witness (l := 0#u32) hen_t1 (by change 0 < _; rw [huLen]; omega) hvLen hsE hsL hsLim
  let en_ev : Kernel.nbe.Engine := { en_s0 with s := { en_s0.s with prop_val := 1#u32 } }
  have hsePV : StoreExtends en_s0.s en_ev.s := {
    uLevelsExt := ArenaExtends.refl _, valsLen := le_rfl, valsSame := fun _ _ => rfl
    envsLen := le_rfl, envsSame := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    frameValsLen := le_rfl, frameValsSame := fun _ _ => rfl
    spinesLen := le_rfl, spinesSame := fun _ _ => rfl
    spineArgsLen := le_rfl, spineArgsSame := fun _ _ => rfl
    listsLen := le_rfl, listsSame := fun _ _ => rfl
    substsLen := le_rfl, substsSame := fun _ _ => rfl
  }
  have hEnvBackPV : ∀ id k sub get, EnvDenotes en_ev.s id k sub get → EnvDenotes en_s0.s id k sub get := by
    intro id k sub get hd; induction hd with
    | @root _ h1 h2 h3 h4 h5 h6 => exact .root (s := en_s0.s) h1 h2 h3 h4 h5 h6
    | @cons _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 _ ih => exact .cons (s := en_s0.s) h1 h2 h3 h4 h5 h6 h7 h8 ih
    | @dense _ h1 h2 h3 h4 h5 h6 => exact .dense (s := en_s0.s) h1 h2 h3 h4 h5 h6
    | @sparse _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 _ ih => exact .sparse (s := en_s0.s) h1 h2 h3 h4 h5 h6 h7 h8 ih
  have hCoreEv : StoreCore (EvalWorld.seed t₁) en_ev.s := {
    uLevelsWF := hPs0.1.1.store.uLevelsWF, srcZeroLevel := hPs0.1.1.store.srcZeroLevel
    valsNonEmpty := hPs0.1.1.store.valsNonEmpty, envsNonEmpty := hPs0.1.1.store.envsNonEmpty
    listsNonEmpty := hPs0.1.1.store.listsNonEmpty, spinesNonEmpty := hPs0.1.1.store.spinesNonEmpty
    acyclic := ⟨
      (fun i hi => by
        have ha := hPs0.1.1.store.acyclic.1 i hi
        cases hvl : (en_s0.s.vals.val[i]'hi).val <;> simp only [hvl] at ha ⊢
        · cases ‹Kernel.nbe.Head› <;> exact ha
        · exact ⟨ha.1, fun k sub get hd => ha.2 k sub get (hEnvBackPV _ _ _ _ hd)⟩
        · exact ⟨ha.1, fun k sub get hd => ha.2 k sub get (hEnvBackPV _ _ _ _ hd)⟩
        · exact ⟨ha.1, ha.2.1, fun k sub get hd => ha.2.2 k sub get (hEnvBackPV _ _ _ _ hd)⟩
        · exact ha
        · trivial),
      (fun e he => let ⟨k, sub, get, hd⟩ := hPs0.1.1.store.acyclic.2.1 e he; ⟨k, sub, get, hd.mono hsePV⟩),
      hPs0.1.1.store.acyclic.2.2.1, hPs0.1.1.store.acyclic.2.2.2.1, hPs0.1.1.store.acyclic.2.2.2.2⟩
    envIndexInv := fun i hi hne => by
      obtain ⟨he, h1, h2, hfs, hp, hlen, hsub, hden⟩ := hPs0.1.1.store.envIndexInv i hi hne
      exact ⟨he, h1, h2, hfs, hp, hlen, hsub, fun k sub getP hd =>
        let ⟨getE, hdE, hg⟩ := hden k sub getP (hEnvBackPV _ _ _ _ hd); ⟨getE, hdE.mono hsePV, hg⟩⟩
    instsWF := hPs0.1.1.store.instsWF, scopesInv := hPs0.1.1.store.scopesInv
    sortsInv := hPs0.1.1.store.sortsInv, varsInv := hPs0.1.1.store.varsInv
    importedInv := hPs0.1.1.store.importedInv, propValInv := fun _ => hSlot1
    substIdsInv := hPs0.1.1.store.substIdsInv
  }
  have hStoreEv : StoreInv (EvalWorld.seed t₁) en_ev.s :=
    ⟨hCoreEv,
     cachesInv_mono_tables hPs0.1.1.store.toCachesInv hsePV rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl)
       (fun v hv hne => by
         have h0 := hPs0.1.1.store.whnfOrDomainInv v hv hne
         cases hvl : (en_s0.s.vals.val[v.val]'hv).val <;> simp only [hvl] at h0 ⊢
         all_goals try exact h0.mono hsePV
         all_goals trivial)
       (fun v hv h1 h2 => (hPs0.1.1.store.redInv v hv h1 h2).mono hsePV)⟩
  have hSliceEv : SliceStore (EvalWorld.seed t₁) en_ev.env en_ev.s := ⟨
    (fun i hi => by
      have h0 := hPs0.1.2.1.1 i hi
      generalize (en_s0.s.vals.val[i]'hi).val = vv at h0 ⊢
      cases vv with
      | LamType _ _ _ =>
        exact ⟨h0.1, h0.2.1, h0.2.2.1, fun k sub get hd => h0.2.2.2 k sub get (hEnvBackPV _ _ _ _ hd)⟩
      | Neutral hd _ => cases hd with | Const _ _ cl => cases cl <;> exact h0 | _ => exact h0
      | _ => exact h0),
    hPs0.1.2.1.2⟩
  have hPev : PreservesEngine (EvalWorld.seed t₁) en_t1 en_ev :=
    PreservesEngine.trans hPs0 ⟨⟨{ hPs0.1.1 with store := hStoreEv }, hSliceEv, hPs0.1.2.2⟩,
      { EngineExtends.refl en_s0 with storeExt := hsePV }⟩
  have hEvalLeaf : Kernel.nbe.Engine.eval_leaf en_t1 ROOT_ENV 0#u32 = Result.ok (.Ok 1#u32, en_ev) := by
    rw [Kernel.nbe.Engine.eval_leaf.eq_def]; unfold Kernel.nbe.Engine.view Kernel.nbe.View.node
    have hgetNone : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Kernel.expr_ast.Node)
        en_t1.nodes 0#usize = Result.ok none := by
      unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
      simp [hndVal]
    have hpv : en_t1.s.prop_val = Kernel.nbe.UNUSED :=
      hpropV.trans (UScalar.eq_of_val_eq (by unfold Kernel.nbe.UNUSED UNUSED_V; rfl))
    have hneF : core.cmp.PartialEq.ne.trait_default Kernel.nbe.V.Insts.CoreCmpPartialEqV
        Kernel.nbe.UNUSED Kernel.nbe.UNUSED = Result.ok false := by
      unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
        Kernel.nbe.V.Insts.CoreCmpPartialEqV Kernel.nbe.V.Insts.CoreCmpPartialEqV.eq
      simp [Kernel.nbe.UNUSED]
    simp only [bind_ok, lift, cast_usize_u32 0#u32 0#usize rfl, hgetNone, htEq,
      Kernel.term.Terms.Insts.CoreOpsDerefDerefStorage.deref, arena_index_zero hnCell0,
      hpv, hneF, Bool.false_eq_true, ↓reduceIte]
    refine bind_step (m := Kernel.nbe.Engine.sort en_t1 0#u32) hsort0 rfl
  have hViewVal1 : Kernel.nbe.View.val (Kernel.nbe.View.mk en_ev.t en_ev.s en_ev.nodes en_ev.meta
      en_ev.env en_ev.context (alloc.vec.Vec.deref en_ev.locals) en_ev.known) 1#u32 = Result.ok (.«Sort» 0#u32) := by
    unfold Kernel.nbe.View.val
    have hsl : (en_ev.s.vals.val[1]'hv1Lt).val = .«Sort» 0#u32 := by
      simp only [slotVal, List.getElem?_eq_getElem hv1Lt, Option.map_some, Option.some.injEq] at hSlot1; exact hSlot1
    have hidx1 := vec_index_eq (v := en_ev.s.vals) (idx := 1#usize) hv1Lt rfl
    simp only [lift, bind_ok, cast_usize_u32 1#u32 1#usize rfl, hidx1]
    exact congrArg Result.ok hsl
  have hWhnf : Kernel.nbe.Engine.whnf en_ev 1#u32 = Result.ok (.Ok 1#u32, en_ev) := by
    rw [Kernel.nbe.Engine.whnf.eq_def]; unfold Kernel.nbe.Engine.view; simp only [bind_ok, hViewVal1, Bool.false_eq_true, ↓reduceIte]
  have hSortLvl : Kernel.nbe.Engine.sort_level en_ev 1#u32 = Result.ok (.Ok 0#u32, en_ev) := by
    rw [Kernel.nbe.Engine.sort_level.eq_def, hWhnf, bind_ok]; unfold Kernel.nbe.Engine.view; simp [hViewVal1]
  have hConv : Kernel.nbe.Engine.conv_types en_ev 1#u32 1#u32 = Result.ok (.Ok true, en_ev) := by
    rw [Kernel.nbe.Engine.conv_types.eq_def]; simp [Kernel.nbe.V.Insts.CoreCmpPartialEqV.eq]
  have hEvalPost : EvalPost (EvalWorld.seed t₁) en_ev.s ROOT_ENV 0#u32 1#u32 := by
    refine ⟨hv1Lt, fun s' _ hs' _ => .sort (slotVal_mono hs' hSlot1), ?_⟩
    intro W' s' hW' hs' hCore' _ Γ ρ ps₀ hnd₀ k ls σ e' hΓ hDen hEnv
    cases hDen with
    | sort hn' hu =>
      rename_i u
      cases Option.some.inj ((hW'.nodesExt 0 _ hnCell0).symm.trans hn')
      have hu0 : u = .zero := UnivDenotes.functional hu ⟨.zero, .zero (hW'.srcLevelsExt 0 _ hlZero), rfl⟩
      subst hu0
      exact ⟨.sort .zero, .sort (slotVal_mono hs' hSlot1) ⟨.zero, .zero hCore'.uLevelsWF.zeroAt0, rfl⟩,
        fun T hTyp => by simpa [Metalean.Expr.instL, Metalean.Expr.subst] using hTyp⟩
    | bound _ hn' | free hn' _ | const hn' _ _ _ _ | app hn' _ _ | lam hn' _ _
    | pi hn' _ _ | letE hn' _ _ _ | natLit hn' _ | strLit hn' _ | proj hn' _ _ _ _ _ _ _ _ _ =>
      cases (hW'.nodesExt 0 _ hnCell0).symm.trans hn'
  have hWhnfPost : WhnfPost (EvalWorld.seed t₁) en_ev.s 1#u32 1#u32 :=
    ⟨hv1Lt, fun s' _ hs' _ => .sort (slotVal_mono hs' hSlot1),
     fun W' s' _ _ _ _ Γ ρ x hΓ hRep _ => ⟨x, hRep, fun T hTyp => hTyp⟩⟩
  have hSLPost : SortLevelPost (EvalWorld.seed t₁) en_ev.s 1#u32 0#u32 :=
    ⟨by change 0 < arenaLen en_s0.s.u.levels; rw [hsuEq, huLen]; omega,
     fun W' s' _ hs' hCore' _ Γ ρ x T hΓ hRep hTyp => by
       cases hRep with
       | sort hslot hu =>
         rename_i u
         cases Option.some.inj ((slotVal_mono hs' hSlot1).symm.trans hslot)
         have hu0 : u = .zero := UnivDenotes.functional hu ⟨.zero, .zero hCore'.uLevelsWF.zeroAt0, rfl⟩
         subst hu0; exact ⟨.zero, ⟨.zero, .zero hCore'.uLevelsWF.zeroAt0, rfl⟩, hTyp⟩
       | _ => simp [slotVal_mono hs' hSlot1] at *⟩
  have hConvPost : StrongConvPost (EvalWorld.seed t₁) en_ev.s 1#u32 1#u32 := by
    intro W' s' _ hs' hCore' _ Γ ρ x y Tx Ty hΓ hRx hRy hTx hTy
    cases hRx with
    | sort h1 hu1 =>
      rename_i u
      cases Option.some.inj ((slotVal_mono hs' hSlot1).symm.trans h1)
      cases hRy with
      | sort h2 hu2 =>
        rename_i u_1
        cases Option.some.inj ((slotVal_mono hs' hSlot1).symm.trans h2)
        have hu1' : u = .zero := UnivDenotes.functional hu1 ⟨.zero, .zero hCore'.uLevelsWF.zeroAt0, rfl⟩
        have hu2' : u_1 = .zero := UnivDenotes.functional hu2 ⟨.zero, .zero hCore'.uLevelsWF.zeroAt0, rfl⟩
        subst hu1'; subst hu2'; exact hTx
      | _ => simp [slotVal_mono hs' hSlot1] at *
    | _ => simp [slotVal_mono hs' hSlot1] at *
  exact ⟨t₁, en_t1, en_ev, hen_t1, hEvalLeaf, hPev, hEvalPost, hWhnf, hWhnfPost, hSortLvl, hSLPost, hConv, hConvPost⟩

end Probe.Witnesses
