import Layered.Check.ValidateTrack
import Layered.Check.StageObligations
import Layered.Check.CallDecls

/-!
# The literal support's spellings across an inductive block

The names a literal's support needs are among the kernel's fixed spellings, and a tracked cache keeps every fixed
spelling's lookup. So a step that keeps those lookups, extends the name keys and keeps the rows keeps the literal
support spelled.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- `Environment::recursor_family` reads the name's key and the declarations: its result carries to an
environment with the same declarations and the same key at the name. -/
theorem recursor_family_env {ev ev' : env.Environment} {n : U32} {o : Option U32}
    (hd : ev'.decls = ev.decls)
    (hk : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev'.name_keys (UScalar.cast .Usize n) =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev.name_keys (UScalar.cast .Usize n))
    (h : env.Environment.recursor_family ev n = Result.ok o) : env.Environment.recursor_family ev' n = Result.ok o := by
  have hk' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      env.NameKey.Insts.Leap_kernelStoragePageRecord ev'.name_keys (UScalar.cast .Usize n) =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys (UScalar.cast .Usize n) := hk

  have slot : ev'.recursor_slot n = ev.recursor_slot n := by
    unfold env.Environment.recursor_slot
    simp only [lift, bind_ok, hk']
  have reserved (parent : U32) (index : Usize) :
      ev'.reserves_slot parent index = ev.reserves_slot parent index := by
    unfold env.Environment.reserves_slot
    rw [hd]
  unfold env.Environment.recursor_family at h ⊢
  simp only [slot, reserved]
  exact h

/-- `Environment::taken` reads the rows and the name's key: its result carries to an environment with
the same rows and the same key at the name. -/
theorem taken_env {ev ev' : env.Environment} {n : U32} {b : Bool} (hd : ev'.decls = ev.decls)
    (hk : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev'.name_keys (UScalar.cast .Usize n) =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev.name_keys (UScalar.cast .Usize n))
    (h : env.Environment.taken ev n = Result.ok b) : env.Environment.taken ev' n = Result.ok b := by
  unfold env.Environment.taken at h ⊢
  simp only [lift, bind_ok] at h ⊢
  rw [hd]
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  rw [hc, bind_ok]
  cases c with
  | true =>
    simp only [↓reduceIte] at h ⊢
    exact h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    rw [recursor_family_env hd hk ho, bind_ok]
    exact h

/-- A name step keeps the key of a name that has one. -/
theorem NameStep.key_index {ev ev' : env.Environment} {n : U32} {k : env.NameKey} (hs : NameStep ev ev')
    (hk : arenaCell ev.name_keys n.val = some k) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev'.name_keys (UScalar.cast .Usize n) =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev.name_keys (UScalar.cast .Usize n) := by
  have h1 : arenaCell ev.name_keys (UScalar.cast .Usize n).val = some k := by rw [cast_usize_val]; exact hk
  have h2 : arenaCell ev'.name_keys (UScalar.cast .Usize n).val = some k := hs.2.2.2.2 _ _ h1
  rw [arena_index_of_cell h1, arena_index_of_cell h2]

end Layered.Check
