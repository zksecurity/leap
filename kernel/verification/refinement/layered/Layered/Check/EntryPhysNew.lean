import Layered.Check.EntryPhysCore
import Layered.Check.InputBuilders
import Layered.Check.NdjsonTables

/-! `Input::new` starts with the tables of an entry point. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms
open Metalean Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

theorem indexMap_default_ok {P : U32 → Prop} {m : parse.IndexMap}
    (h : parse.IndexMap.Insts.CoreDefaultDefault.default = Result.ok m) : IndexMapOK P m := by
  unfold parse.IndexMap.Insts.CoreDefaultDefault.default at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv
  have hv' := (Result.ok_injective hv).symm
  have hc : hm.contents = KernelModel.FiniteMap.empty := by
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, -, hhm⟩ := bind_eq_ok hhm
    rw [← Result.ok_injective hhm]
  refine ⟨fun x hx => ?_, fun k x hk => ?_, fun i hi => ?_⟩
  · rw [hv'] at hx; simp [alloc.vec.Vec.new] at hx
  · rw [hc] at hk; simp [fmLook, KernelModel.FiniteMap.empty] at hk
  · exact absurd hi (fun h => Nat.not_lt_zero i.val h)

/-- `Input::new` (`parse.rs:378-430`) starts with the tables of an entry point: the index maps hold the root name
and level, nothing is recorded, and no mutual block is open. -/
theorem input_new_entryPhys {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ : parse.Input} {enabled : Bool} (hnew : parse.Input.new threads enabled = Result.ok inp₀) : EntryPhys inp₀ := by
  unfold parse.Input.new at hnew
  obtain ⟨t, ht, hnew⟩ := bind_eq_ok hnew
  obtain ⟨e, he, hnew⟩ := bind_eq_ok hnew
  obtain ⟨-, hnt, -⟩ := env_new_invariants (t := t) he
  obtain ⟨im, him, hnew⟩ := bind_eq_ok hnew
  obtain ⟨levels, hlevels, hnew⟩ := bind_eq_ok hnew
  obtain ⟨im1, him1, hnew⟩ := bind_eq_ok hnew
  iterate 6 obtain ⟨_, -, hnew⟩ := bind_eq_ok hnew
  obtain ⟨nm, hnm, hnew⟩ := bind_eq_ok hnew
  iterate 7 obtain ⟨_, -, hnew⟩ := bind_eq_ok hnew
  cases Result.ok_injective hnew
  have hlv : arenaCell t.u.levels (0#u32).val = some .Zero := (terms_new_invariants ht).2.2.2.2 0
  have hsingle (im : parse.IndexMap) (him : parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter (ingest.Index × U32) 1#usize)
      (Array.make 1#usize ([(ingest.Index.Small 0#u64, 0#u32)])) = Result.ok im) : ∀ {P : U32 → Prop}, P 0#u32 → IndexMapOK P im := by
    intro P hP
    unfold parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter at him
    obtain ⟨m0, hm0, him⟩ := bind_eq_ok him
    obtain ⟨it, hit, him⟩ := bind_eq_ok him
    unfold parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop at him
    obtain ⟨⟨o, it1⟩, hn, him⟩ := bind_eq_ok him
    simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter] at hit
    cases Result.ok_injective hit
    simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
      StdModel.arrayNext] at hn
    cases Result.ok_injective hn
    obtain ⟨m1, hm1, him⟩ := bind_eq_ok him
    unfold parse.IndexMap.Insts.CoreIterTraitsCollectFromIteratorPairIndexU32.from_iter_loop at him
    obtain ⟨⟨o2, it2⟩, hn2, him⟩ := bind_eq_ok him
    simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
      StdModel.arrayNext] at hn2
    cases Result.ok_injective hn2
    cases Result.ok_injective him
    exact indexMap_insert_ok (indexMap_default_ok hm0) hP hm1
  simp only [node_memo.NodeMemo.Insts.CoreDefaultDefault.default] at hnm
  cases Result.ok_injective hnm
  refine ⟨⟨⟨hsingle im him ⟨_, hnt.2.2.2.1⟩, hsingle levels hlevels ⟨_, hlv⟩, indexMap_default_ok him1⟩, rfl, ?_⟩, rfl⟩
  unfold DepClosed
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun u x hm => by simp [MarkedB, memoFlag, alloc.vec.Vec.new] at hm,
    fun u hm => by simp [MarkedB, memoFlag, alloc.vec.Vec.new] at hm, fun _ _ => rfl⟩


end Layered.Check
