import Layered.Check.Ctors
import Layered.Check.LitReplays
import Layered.Check.LitOcc
import Layered.Check.CtorFieldsWF

/-!
# Constructor telescope parameter handle lemmas
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Terms
open Leap.EndStatement (arenaCell termCell)
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A constructor walk binds its parameter binders to the block's parameter handles, in order. -/
theorem CtorTele.param_handles {rows : U32 → Option env.Decl} {W : World} {T : LocalTable} {Δ : Ctx}
    {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl} {f : inductive.Fields}
    {inds : Slice inductive.Ind} {lvls : Slice U32}
    {s s'' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {e ef : U32}
    {xs : List U32}
    (h : CtorTele (termCell ckF.en.t.scope) (CtorStep rows W T Δ ckF np ps ul f inds lvls) s e xs s'' ef) :
    ∀ k (hk : k < xs.length), s.1.length + k < np.val → ps.val[s.1.length + k]? = some (xs[k]'hk) := by
  induction h with
  | stop _ _ => intro k hk; simp at hk
  | @pi s0 s1 s2 e0 a b x xs0 ef0 hc hp _ ih =>
    intro k hk hlt
    obtain ⟨ck0, q, ra, d, hs1, -, -, -, -, -, -, harg⟩ := hp
    cases k with
    | zero =>
      obtain ⟨h1, -⟩ := harg.1 (by omega)
      simpa using h1
    | succ k =>
      have hl : s1.1.length = s0.1.length + 1 := by rw [hs1]; simp
      have := ih k (by simpa using hk) (by omega)
      rw [hl] at this
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

end Layered.Check
