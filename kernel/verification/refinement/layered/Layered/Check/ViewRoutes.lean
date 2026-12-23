import Layered.Check.EnvNames

/-! # The routes a module view reads for a raw spelling key -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

theorem visible_owned {views : parse.views.ModuleViews} {cur owner row n : U32}
    (hCurrent : views.current = some cur)
    (hOwner : storage.packed.OwnerMap.lookup_entry views.owners n = Result.ok (some (owner, row))) :
    parse.views.ModuleViews.visible views n = parse.views.ModuleViews.includes views cur owner := by
  unfold parse.views.ModuleViews.visible storage.packed.OwnerMap.owner
  simp [hCurrent, hOwner, core.option.Option.map,
    storage.packed.OwnerMap.owner.closure.Insts.CoreOpsFunctionFnOnceTuplePairU32U32U32.call_once]

private theorem includes_total {views : parse.views.ModuleViews} {cur owner : U32}
    {closure : alloc.vec.Vec U64}
    (hClosure : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord views.closures
      (UScalar.cast .Usize cur) = Result.ok closure) :
    ∃ b, parse.views.ModuleViews.includes views cur owner = Result.ok b := by
  unfold parse.views.ModuleViews.includes
  simp only [lift, bind_ok, hClosure]
  obtain ⟨q, hq, _⟩ := UScalar.div_spec (UScalar.cast .Usize owner) (y := 64#usize) (by decide)
  rw [hq, bind_ok]
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
  simp only [bind_ok]
  cases hWord : (alloc.vec.Vec.deref closure).val[q.val]? with
  | none => exact ⟨false, rfl⟩
  | some word =>
    unfold core.option.Option.is_some_and
      parse.views.ModuleViews.includes.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool
      parse.views.ModuleViews.includes.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U64Bool.call_once
    dsimp only
    have hRem : ∃ r, owner % 64#u32 = Result.ok r := by
      change ∃ r, UScalar.rem owner 64#u32 = Result.ok r
      unfold UScalar.rem
      have h64 : (64#u32).val = 64 := rfl
      split
      · exact ⟨_, rfl⟩
      · rename_i h; simp [h64] at h
    obtain ⟨r, hr⟩ := hRem
    simp only [hr, lift, bind_ok]
    unfold Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand
    simp only [bind_ok]
    exact ⟨_, rfl⟩

theorem visible_total {views : parse.views.ModuleViews} {n : U32}
    (ownerLookup : ∃ entry, storage.packed.OwnerMap.lookup_entry views.owners n = Result.ok entry)
    (hClosure : ∀ cur, views.current = some cur →
      ∃ closure, storage.Base.Insts.CoreOpsIndexIndexUsizeT.index alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord views.closures
        (UScalar.cast .Usize cur) = Result.ok closure) :
    ∃ b, parse.views.ModuleViews.visible views n = Result.ok b := by
  cases hCurrent : views.current with
  | none => exact ⟨true, by simp [parse.views.ModuleViews.visible, hCurrent]⟩
  | some cur =>
    obtain ⟨entry, hOwner⟩ := ownerLookup
    cases entry with
    | none =>
      exact ⟨true, by
        simp [parse.views.ModuleViews.visible, hCurrent, storage.packed.OwnerMap.owner, hOwner,
          core.option.Option.map]⟩
    | some pair =>
      obtain ⟨owner, row⟩ := pair
      rw [visible_owned hCurrent hOwner]
      obtain ⟨_, hCl⟩ := hClosure cur hCurrent
      exact includes_total (owner := owner) hCl

/-- The unpacked local map supplies a returning route for any raw key,
including one whose declaration is still absent. -/
theorem visible_constant_total {inp : parse.Input} (hLocal : inp.views.local.flat = none) (n : U32) :
    ∃ dst, parse.views.Input.visible_constant inp n = Result.ok dst := by
  unfold parse.views.Input.visible_constant
  have hLen : ∃ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = Result.ok len := by
    simp only [storage.Map.impl.len, hLocal, core.option.Option.is_none, Option.isNone,
      ↓reduceIte, std.collections.hash.map.HashMap.len]
    exact ⟨_, rfl⟩
  obtain ⟨_, hLen⟩ := hLen
  rw [hLen, bind_ok]
  split
  · exact ⟨n, rfl⟩
  · unfold storage.Map.get
    rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
      U32.Insts.CoreHashHash lawfulEq_u32 inp.views.local.local n, bind_ok]
    cases ((inp.views.local.local.contents.entries.find? fun p => decide (id p.1 = n)).map Prod.snd) with
    | none =>
      exact ⟨n, by simp [hLocal, core.option.Option.is_none, core.option.OptionShared0T.copied,
        core.option.Option.unwrap_or]⟩
    | some dst =>
      exact ⟨dst, by simp [core.option.OptionShared0T.copied, core.option.Option.unwrap_or]⟩

end Layered.Check
