import Layered.Check.VerifierFrameOperations
import Layered.Check.VerifierStart
import Layered.Check.VerdictProvenance
import Layered.Check.VerifierRewind
import Layered.Check.HoldsRefusal

/-!
# The term-store frame of a verifier run

`TermsFrame t t'`: the store at `t'` is valid (`StoreOK`, `LevelArenaWF`, `InstOK`), its node,
metadata and level arenas have the values at `t`, and its arenas stay private with the same base
wherever those at `t` are private.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The term-store frame of a returning authorization. -/
def TermsFrame (t t' : term.Terms) : Prop :=
  StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    TermArenasEq t'.scope t.scope ∧ arenaVals t'.u.levels = arenaVals t.u.levels ∧
    TermsSameFork t t' ∧ PackingKeep t t'

/-- The store and environment an authorization starts from. -/
structure FrameIn (rows : U32 → Option env.Decl) (ev : env.Environment) (ctx : synthetic.Context)
    (t : term.Terms) : Prop where
  store : StoreOK t.u.levels t.scope
  levels : LevelArenaWF t.u.levels
  inst : InstOK t
  envOK : EnvOK t ev ctx rows

theorem SameFork.refl {α : Type} (a : verified_arena.Arena α) : SameFork a a := fun h => ⟨h, rfl⟩

theorem SameFork.trans {α : Type} {a b c : verified_arena.Arena α} (h : SameFork a b) (h' : SameFork b c) :
    SameFork a c := fun p => ⟨(h' (h p).1).1, (h' (h p).1).2.trans (h p).2⟩

theorem TermsFrame.refl {rows ev ctx} {t : term.Terms} (h : FrameIn rows ev ctx t) : TermsFrame t t :=
  ⟨h.store, h.levels, h.inst, TermArenasEq.refl _, rfl,
    ⟨SameFork.refl _, SameFork.refl _, SameFork.refl _, SameFork.refl _, SameFork.refl _, SameFork.refl _,
      SameFork.refl _, rfl, SameFork.refl _⟩, PackingKeep.refl t⟩

theorem TermsFrame.trans {t u v : term.Terms} (a : TermsFrame t u) (b : TermsFrame u v) : TermsFrame t v := by
  obtain ⟨-, -, -, ea, la, ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩, pa⟩ := a
  obtain ⟨sb, wb, ib, eb, lb, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩, pb⟩ := b
  exact ⟨sb, wb, ib, eb.trans ea, lb.trans la,
    ⟨f1.trans g1, f2.trans g2, f3.trans g3, f4.trans g4, f5.trans g5, f6.trans g6, f7.trans g7, g8.trans f8,
      f9.trans g9⟩,
    pa.trans pb⟩

end Layered.Check
