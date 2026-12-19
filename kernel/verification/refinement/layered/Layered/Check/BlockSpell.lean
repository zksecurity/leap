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

/-- The digit loop of `Environment::recursor_family` run at the environment `e'`. -/
def recursorFamilyLoopAt (e' : env.Environment) (n family : U32) (part : alloc.sync.Arc Str) (bytes : Slice U8)
    (i i1 i2 i3 i4 : U8) (s : Str) (val bi : Usize) : Result (_root_.Sum (Option U32) Usize) :=
  env.Environment.recursor_family_loop e' n family part bytes val bi i i1 i2 i3 i4 s

/-- The digit loop of `Environment::recursor_family` (`env.rs:582-599`) does not read the environment it carries. -/
theorem recursor_family_loop_env (e : env.Environment) (n family : U32) (part : alloc.sync.Arc Str)
    (bytes : Slice U8) (i i1 i2 i3 i4 : U8) (s : Str) :
    ∀ (val bi : Usize) r,
      env.Environment.recursor_family_loop e n family part bytes val bi i i1 i2 i3 i4 s = Result.ok r →
      ∀ e', recursorFamilyLoopAt e' n family part bytes i i1 i2 i3 i4 s val bi = Result.ok r := by
  partial_induct env.Environment.recursor_family_loop
  intro loop ih val bi r h e'
  unfold recursorFamilyLoopAt
  rw [env.Environment.recursor_family_loop]
  by_cases hb : bi < Slice.len bytes
  · simp only [hb, ↓reduceIte] at h ⊢
    obtain ⟨b, hbx, h⟩ := bind_eq_ok h
    rw [hbx, bind_ok]
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    rw [hb1, bind_ok]
    cases b1 with
    | false => simpa using h
    | true =>
      simp only [↓reduceIte, lift, bind_ok] at h ⊢
      split at h
      · split at h
        · exact ih _ _ _ h e'
        · exact h
      · exact h
  · simp only [hb, ↓reduceIte] at h ⊢
    exact h

private theorem bind_eq_of {α β : Type} {x : Result α} {f : α → Result β} {a : α} {b : β} (hx : x = Result.ok a)
    (hf : f a = Result.ok b) : Aeneas.Std.bind x f = Result.ok b := by
  rw [hx, bind_ok]
  exact hf

/-- `Environment::recursor_family` (`env.rs:574-604`) reads the name's key and the declarations: its result carries to an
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

  have hL : ∀ (family : U32) (part : alloc.sync.Arc Str) (bytes : Slice U8) (val bi : Usize) (i i1 i2 i3 i4 : U8)
      (s : Str) r, env.Environment.recursor_family_loop ev n family part bytes val bi i i1 i2 i3 i4 s = Result.ok r →
      env.Environment.recursor_family_loop ev' n family part bytes val bi i i1 i2 i3 i4 s = Result.ok r :=
    fun family part bytes val bi i i1 i2 i3 i4 s r hr =>
      recursor_family_loop_env ev n family part bytes i i1 i2 i3 i4 s val bi r hr ev'
  unfold env.Environment.recursor_family at h ⊢
  simp only [lift, bind_ok] at h ⊢
  rw [hk']
  obtain ⟨nk, hnk, h⟩ := bind_eq_ok h
  rw [hnk, bind_ok]
  cases nk with
  | Root => exact h
  | Num p k => exact h
  | Str family part =>
    dsimp only at h ⊢
    obtain ⟨bytes, hb, h⟩ := bind_eq_ok h
    rw [hb, bind_ok]
    by_cases c3 : bytes.len < 3#usize
    · simp only [c3, ↓reduceIte] at h ⊢
      exact h
    simp only [c3, ↓reduceIte] at h ⊢
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    rw [hi2, bind_ok]
    by_cases c2 : (i2 != 114#u8) = true
    · simp only [c2, ↓reduceIte] at h ⊢
      exact h
    simp only [c2] at h ⊢
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    rw [hi3, bind_ok]
    by_cases c1 : (i3 != 101#u8) = true
    · simp only [c1, ↓reduceIte] at h ⊢
      exact h
    simp only [c1] at h ⊢
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    rw [hi4, bind_ok]
    by_cases c0 : (i4 != 99#u8) = true
    · simp only [c0, ↓reduceIte] at h ⊢
      exact h
    simp only [c0] at h ⊢
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    refine bind_eq_of (a := s1) ?_ (by rw [hd]; exact h)
    by_cases c4 : bytes.len = 3#usize
    · simp only [c4, ↓reduceIte] at hs1 ⊢
      exact hs1
    simp only [c4, ↓reduceIte] at hs1 ⊢
    obtain ⟨i6, hi6, hs1⟩ := bind_eq_ok hs1
    rw [hi6, bind_ok]
    by_cases c6 : (i6 != 95#u8) = true
    · simp only [c6, ↓reduceIte] at hs1 ⊢
      exact hs1
    simp only [c6] at hs1 ⊢
    by_cases c5 : bytes.len = 4#usize
    · simp only [c5, ↓reduceIte] at hs1 ⊢
      exact hs1
    simp only [c5, ↓reduceIte] at hs1 ⊢
    obtain ⟨i8, hi8, hs1⟩ := bind_eq_ok hs1
    rw [hi8, bind_ok]
    by_cases c8 : i8 = 48#u8
    · simp only [c8, ↓reduceIte] at hs1 ⊢
      exact hs1
    simp only [c8, ↓reduceIte] at hs1 ⊢
    obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
    rw [hL _ _ _ _ _ _ _ _ _ _ _ _ hs2, bind_ok]
    exact hs1

/-- `Environment::taken` (`env.rs:607-609`) reads the rows and the name's key: its result carries to an environment with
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
