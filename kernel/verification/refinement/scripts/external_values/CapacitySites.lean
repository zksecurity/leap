import Kernel.FunsExternal
import LeapRefinement.Models.Host

/-!
# `HashMap::capacity` at its consumers

Rust's capacity is a function of a map's history (bucket count after reserves, removals and clears), not of
its contents; the model only promises `len ≤ capacity`. Each consumer below is stated for every capacity
value `c` at its call, so that what it shows holds whatever Rust returned.

* `Cache::release` and `Interner::clear_local` branch on `c ≤ 16384`: one arm clears the map in place, the
  other replaces it with a fresh default. Both arms give the same state for every `c`. (In Rust the two arms
  leave different allocations, and so different later capacities and iteration orders; the order rows hold
  for every permutation for that reason.)
* `Map::capacity` and `Interner::allocation_counts` feed only the `KERNEL_INDEX_STATS` lines that
  `Input::finish_read` formats and prints; no other declaration of the generated image reads them.
-/

open Aeneas Aeneas.Std Result Kernel

namespace CapacitySites

/-- `Cache::release` at capacity `c`, as the generated body has it after its `capacity` call. -/
def releaseAt (self : verified_cache.Cache) (c : Usize) : Result verified_cache.Cache :=
  if c <= 16384#usize then do
    let hm ← std.collections.hash.map.HashMap.clear self.data
    ok { data := hm }
  else do
    let hm ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
      Std.U128 Std.U32 rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
    ok { data := hm }

/-- The generated `release` is `releaseAt` at the model's capacity. -/
theorem release_eq (self : verified_cache.Cache) :
    verified_cache.Cache.release self =
      releaseAt self (KernelModel.mapCapacity self.data) := by
  simp [verified_cache.Cache.release, releaseAt, std.collections.hash.map.HashMap.capacity.eq_source, std.collections.hash.map.HashMap.capacity.source]

/-- Whatever capacity Rust reports, `release` gives the same cache: an empty map. -/
theorem release_any_capacity (self : verified_cache.Cache) (c : Usize) :
    releaseAt self c = ok { data := ⟨KernelModel.FiniteMap.empty, by simp [KernelModel.FiniteMap.empty]⟩ } := by
  unfold releaseAt
  split <;> simp [std.collections.hash.map.HashMap.clear,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default]

/-- `Interner::clear_local` at capacity `c`. -/
def clearLocalAt {K V : Type} (self : verified_interner.Interner K V) (c : Usize) :
    Result (verified_interner.Interner K V) :=
  if c <= 16384#usize then do
    let hm ← std.collections.hash.map.HashMap.clear self.tail
    ok { self with tail := hm }
  else do
    let hm ← std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
      K V rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
    ok { self with tail := hm }

theorem clear_local_eq {K V : Type} (hashK : core.hash.Hash K) (eqK : core.cmp.Eq K)
    (stable : storage.StableHash K) (cloneK : core.clone.Clone K) (self : verified_interner.Interner K V) :
    verified_interner.Interner.clear_local hashK eqK stable cloneK self =
      clearLocalAt self (KernelModel.mapCapacity self.tail) := by
  simp [verified_interner.Interner.clear_local, clearLocalAt, std.collections.hash.map.HashMap.capacity.eq_source, std.collections.hash.map.HashMap.capacity.source]

/-- Whatever capacity Rust reports, `clear_local` gives the same interner: its tail emptied, the rest kept. -/
theorem clear_local_any_capacity {K V : Type} (self : verified_interner.Interner K V) (c : Usize) :
    clearLocalAt self c =
      ok { self with tail := ⟨KernelModel.FiniteMap.empty, by simp [KernelModel.FiniteMap.empty]⟩ } := by
  unfold clearLocalAt
  split <;> simp [std.collections.hash.map.HashMap.clear,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default]

end CapacitySites
