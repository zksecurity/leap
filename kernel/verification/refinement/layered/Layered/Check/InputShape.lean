import Layered.Check.EnvBacking
import Layered.Check.MapSpec
import Layered.Check.InputPrefix
import Layered.Check.NameTables

/-!
# Unpacked storage of an input

Which of an input's tables have no packed flat backing, insertion keeps a map unpacked, and the pure lookup of a fingerprint cache.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models

namespace Layered.Check

/-- Pure lookup in a `U32 → U128` `FxHashMap`. -/
def fxGetU32 (m : std.collections.hash.map.HashMap U32 U128 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (k : U32) : Option U128 :=
  (m.contents.entries.find? (fun p => decide (p.1 = k))).map Prod.snd

/-- What interning and the transaction steps keep of an environment's representation: the ledgers'
holders, the name arenas' leases, whether the arenas and maps are mapped, the compact interning
table, the saved-declarations undo depth and the written set. -/
def EnvBackingKept (ev ev' : env.Environment) : Prop :=
  ev'.decls_ledger.holders = ev.decls_ledger.holders ∧
  ev'.names_ledger.holders = ev.names_ledger.holders ∧
  ev'.names.leases = ev.names.leases ∧ ev'.name_keys.leases = ev.name_keys.leases ∧
  ev'.names.base.flat.isNone = ev.names.base.flat.isNone ∧
  ev'.name_keys.base.flat.isNone = ev.name_keys.base.flat.isNone ∧
  ev'.name_map.flat.isNone = ev.name_map.flat.isNone ∧
  ev'.name_intern.flat.isNone = ev.name_intern.flat.isNone ∧
  ev'.decls.flat.isNone = ev.decls.flat.isNone ∧
  ev'.compact_name_intern = ev.compact_name_intern ∧
  ev'.saved_decls_undo = ev.saved_decls_undo ∧ ev'.written = ev.written

/-- `Environment::str_name` (`env.rs:539-542`) without a compact interning table changes only the
name tables, the checking cache (kept or dropped), the name map's ledger and the label counter. -/
theorem str_name_frame {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (hc : ev.compact_name_intern = none) (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    ∃ (names : verified_arena.Arena (alloc.sync.Arc Str)) (keys : verified_arena.Arena env.NameKey)
      (map : alloc.sync.Arc (storage.Map (alloc.sync.Arc Str) U32)) (intern : storage.Map env.NameKey U32)
      (cache : Option (alloc.sync.Arc env.CheckingCache)) (ledger : env.MapLedger) (label : U64),
      ev' = { ev with
        names := names
        name_keys := keys
        name_map := map
        name_intern := intern
        checking_cache := cache
        names_ledger := ledger
        last_label := label } ∧
      (cache = ev.checking_cache ∨ cache = none) ∧ EnvBackingKept ev ev' := by
  have hev : ({ ev with compact_name_intern := none } : env.Environment) = ev := by
    cases ev
    cases hc
    rfl
  unfold env.Environment.str_name at h
  obtain ⟨buf, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨i, ev1, buf'⟩, hin, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold env.Environment.str_name_in at hin
  rw [hc] at hin
  simp only [core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair] at hin
  obtain ⟨a, -, hin⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hin
  rw [hev] at hin
  obtain ⟨names, keys, map, intern, cache, ledger, label, rfl, hcache, h1, h2, h3, h4, h5, h6, h7⟩ :=
    intern_name_in_frame (fun hr => by cases hr) hin
  refine ⟨names, keys, map, intern, cache, ledger, label, rfl, hcache, rfl, h7, h1, h3,
    by rw [h2], by rw [h4], by rw [h5], by rw [h6], rfl, rfl, rfl, rfl⟩

/-- `Environment::num_name` (`env.rs`) without a compact interning table changes only the name
tables, the checking cache (kept or dropped), the name map's ledger and the label counter. -/
theorem num_name_frame {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (hc : ev.compact_name_intern = none) (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) :
    ∃ (names : verified_arena.Arena (alloc.sync.Arc Str)) (keys : verified_arena.Arena env.NameKey)
      (map : alloc.sync.Arc (storage.Map (alloc.sync.Arc Str) U32)) (intern : storage.Map env.NameKey U32)
      (cache : Option (alloc.sync.Arc env.CheckingCache)) (ledger : env.MapLedger) (label : U64),
      ev' = { ev with
        names := names
        name_keys := keys
        name_map := map
        name_intern := intern
        checking_cache := cache
        names_ledger := ledger
        last_label := label } ∧
      (cache = ev.checking_cache ∨ cache = none) ∧ EnvBackingKept ev ev' := by
  have hev : ({ ev with compact_name_intern := none } : env.Environment) = ev := by
    cases ev
    cases hc
    rfl
  unfold env.Environment.num_name at h
  obtain ⟨buf, -, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨⟨i, ev1, buf'⟩, hin, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold env.Environment.num_name_in at hin
  rw [hc] at hin
  simp only [core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair] at hin
  rw [hev] at hin
  obtain ⟨names, keys, map, intern, cache, ledger, label, rfl, hcache, h1, h2, h3, h4, h5, h6, h7⟩ :=
    intern_name_in_frame (fun hr => by cases hr) hin
  refine ⟨names, keys, map, intern, cache, ledger, label, rfl, hcache, rfl, h7, h1, h3,
    by rw [h2], by rw [h4], by rw [h5], by rw [h6], rfl, rfl, rfl, rfl⟩

end Layered.Check
