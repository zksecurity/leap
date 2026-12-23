import Layered.Session.ValidateKind
import Layered.Check.StageGate
import Layered.Check.ValidateShape

/-!
# Reserved constructor names at a stage

Two slots displaying the same fixed spelling are the same slot, so the name a constructor slot resolves to is the
block's constructor of that display. Before the block's constructors are declared, a slot of the reserved `Nat`
constructors resolves to nothing; and no family of an accepted block displays a reserved constructor name.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement
open Layered.Session

namespace Layered.Check

theorem bv_natZero : bv (toStr "Nat.zero") = joinBytes `Nat.zero := by
  have hs : "Nat.zero" ∈ constReservedStrings := by decide
  rw [bv, toStr_ascii (lit_fits _ (constReserved_short _ hs)) (constReserved_ascii _ hs)]
  exact (by decide : joinBytes `Nat.zero = "Nat.zero".toList.map Char.toNat).symm

theorem bv_natSucc : bv (toStr "Nat.succ") = joinBytes `Nat.succ := by
  have hs : "Nat.succ" ∈ constReservedStrings := by decide
  rw [bv, toStr_ascii (lit_fits _ (constReserved_short _ hs)) (constReserved_ascii _ hs)]
  exact (by decide : joinBytes `Nat.succ = "Nat.succ".toList.map Char.toNat).symm

/-- The name a fixed spelling's display text maps to is the slot of that display. -/
theorem nameGet_display {ev : env.Environment} (hnt : NameTablesOK ev) {sp : Lean.Name} (hsp : sp ∈ fixedSpellings)
    {text : alloc.sync.Arc Str} (hb : bv text = joinBytes sp) {z z' : U32}
    (hz : arenaCell ev.names z.val = some text) (hz' : nameGet ev text = Result.ok (some z')) : z' = z := by
  obtain ⟨hpl, hne⟩ := fixed_plain sp hsp
  exact spelling_of_mapped hnt hsp (display_denotes hnt hpl hne hz hb) hz hz'

/-- No family of a block that passes validation displays a reserved constructor name. -/
theorem family_text_not_ctor {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {d : env.Decl}
    {nm : alloc.sync.Arc Str}
    (hname : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev.names (UScalar.cast .Usize d.name) =
      Result.ok nm)
    (h : builtins.validate t ev ctx d = Result.ok (.Ok (), t'))
    (hk : ∃ p i c r1 r2 a r3 r4 r5 r6 r7 r8 r9, d.kind = .Inductive p i c r1 r2 a r3 r4 r5 r6 r7 r8 r9) : nm ∉ reservedCtorTexts := by
  intro hmem
  obtain ⟨p, i, c, r1, r2, a, r3, r4, r5, r6, r7, r8, r9, hk⟩ := hk
  have hctor : ∀ {a' : Usize} {par : Str} {np nf : Usize},
      builtins.reserved_shape nm = Result.ok (some (a', .Constructor par np nf)) → False := by
    intro a' par np nf hs
    obtain ⟨induct, params, fields, hk'⟩ := validate_shape_kind hname hs h
    rw [hk] at hk'
    cases hk'
  simp only [reservedCtorTexts, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact hctor reserved_shape_natZero
  · exact hctor reserved_shape_natSucc
  · exact hctor reserved_shape_boolTrue
  · exact hctor reserved_shape_boolFalse

/-- Before the block's constructors are declared, the reserved `Nat` constructor slots are empty when the block's
constructors display the reserved names. -/
theorem nat_ctor_slots_empty {ev : env.Environment} {rows3 : U32 → Option env.Decl} {k3 : nbe.Known} {z s : U32}
    (hnt : NameTablesOK ev)
    (hz : arenaCell ev.names z.val = some (toStr "Nat.zero")) (hs : arenaCell ev.names s.val = some (toStr "Nat.succ"))
    (hz3 : rows3 z = none) (hs3 : rows3 s = none)
    (hslot : ∀ (i : Nat) (text : Str) (m : U32), (knownTexts.map toStr)[i]? = some text →
      (knownOptions k3)[i]? = some (some m) → nameGet ev text = Result.ok (some m) ∧ (rows3 m).isSome) :
    k3.nat_zero = none ∧ k3.nat_succ = none := by
  constructor
  · cases hk : k3.nat_zero with
    | none => rfl
    | some z' =>
      obtain ⟨hget, hrow⟩ := hslot 1 (toStr "Nat.zero") z' (by simp [knownTexts]) (by simp [knownOptions, hk])
      have := nameGet_display hnt (sp := `Nat.zero) (by decide) bv_natZero hz hget
      subst this
      rw [hz3] at hrow
      cases hrow
  · cases hk : k3.nat_succ with
    | none => rfl
    | some s' =>
      obtain ⟨hget, hrow⟩ := hslot 2 (toStr "Nat.succ") s' (by simp [knownTexts]) (by simp [knownOptions, hk])
      have := nameGet_display hnt (sp := `Nat.succ) (by decide) bv_natSucc hs hget
      subst this
      rw [hs3] at hrow
      cases hrow

/-- A family of an accepted block that displays `Nat` has the reserved shape: no parameters and no indices, and
its constructors display `Nat.zero` and `Nat.succ`. -/
theorem nat_family_shape {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {d : env.Decl}
    (hname : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev.names (UScalar.cast .Usize d.name) =
      Result.ok (toStr "Nat"))
    (h : builtins.validate t ev ctx d = Result.ok (.Ok (), t')) :
    ∃ ctors r1 r2 all r3 r4 r5 r6 r7 r8 r9,
      d.kind = .Inductive 0#usize 0#usize ctors r1 r2 all r3 r4 r5 r6 r7 r8 r9 ∧
      ∃ z s, (alloc.vec.Vec.deref ctors).val = [z, s] ∧
        verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev.names (UScalar.cast .Usize z) =
          Result.ok (toStr "Nat.zero") ∧
        verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev.names (UScalar.cast .Usize s) =
          Result.ok (toStr "Nat.succ") := by
  obtain ⟨params, indices, ctors, r1, r2, all, r3, r4, r5, r6, r7, r8, r9, hk, rfl, rfl, -, hm⟩ :=
    validate_shape_kind hname reserved_shape_nat h
  exact ⟨ctors, r1, r2, all, r3, r4, r5, r6, r7, r8, r9, hk, ctors_match_nat hm⟩

end Layered.Check
