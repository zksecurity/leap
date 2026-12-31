import Layered.Session.Ordinary
import Layered.Session.Spelling
import Layered.Check.InternName

/-! The two raw tests needed for capturing a certificate. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Layered.Check

namespace Layered.Session

private theorem component_utf8 {s : String} (short : s.length ≤ 1000) :
    strToUTF8? (toStr s) = some s := by
  apply strToUTF8_of_bytes
  rw [toStr_eq s (lit_fits _ short)]
  simp only [bv, sbv, toStrOfLe, Slice.from_val, List.map_map]
  exact List.map_congr_left fun _ _ => rfl

private theorem canonical_components {ev : env.Environment} {n : U32} {first second : Str}
    (h : vlean.cert.is_canonical_two_part ev n first second = .ok true) :
    ∃ p, env.Environment.name_key ev n = .ok (.Str p second) ∧
      env.Environment.name_key ev p = .ok (.Str 0#u32 first) := by
  unfold vlean.cert.is_canonical_two_part at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h
  obtain ⟨outer, ho, h⟩ := bind_eq_ok h
  cases outer with
  | Root | Num => cases Result.ok_injective h
  | Str p suffix =>
    simp only [lift, alloc.sync.Arc.as_ref, bind_ok] at h
    have ne : core.cmp.impls.PartialEqShared.ne Str.Insts.CoreCmpPartialEqStr suffix second =
        Result.ok (!decide (suffix = second)) := by
      simp [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default, Str.Insts.CoreCmpPartialEqStr.eq]
    rw [ne, bind_ok] at h
    by_cases same : suffix = second
    · subst suffix
      simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      split at h
      · cases Result.ok_injective h
      obtain ⟨inner, hi, h⟩ := bind_eq_ok h
      cases inner with
      | Root | Num => cases Result.ok_injective h
      | Str root component =>
        dsimp only at h
        split at h
        · simp [Str.Insts.CoreCmpPartialEqStr.eq] at h
          subst component
          exact ⟨p, ho, hi⟩
        · cases Result.ok_injective h
    · simp [same] at h

/-- The positive arm uses structural keys and the raw map. In particular it cannot be enabled
by a display alias or by a key with no declaration row. -/
theorem hasVLeanSound_of_tests {ev : env.Environment} {n : U32}
    (root : arenaCell ev.name_keys (0#u32).val = some .Root)
    (canonical : vlean.cert.is_canonical_vlean_sound ev n = .ok true)
    (present : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord ev.decls n = .ok true) :
    HasVLeanSound ev := by
  unfold vlean.cert.is_canonical_vlean_sound at canonical
  obtain ⟨p, suffix, first⟩ := canonical_components canonical
  unfold storage.Map.contains_key at present
  obtain ⟨row, lookup, present⟩ := bind_eq_ok present
  cases row with
  | none => cases Result.ok_injective present
  | some d =>
    refine ⟨n, d, ?_, lookup⟩
    exact .str (name_key_cell_of suffix) (component_utf8 (by decide))
      (.str (name_key_cell_of first) (component_utf8 (by decide)) (.root root))

end Layered.Session
