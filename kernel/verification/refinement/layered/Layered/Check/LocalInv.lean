import Layered.Check.Checker

/-!
# The Engine Invariant under Checker Locals

`Inv` reads the engine's terms only through `WorldMatches` and its checker locals only through the
open locals of the current context, so an engine whose terms are replaced and whose checker locals
are appended to keeps `Inv` once the world matches it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem Inv.withLocals {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (h : Inv W G Δ en)
    (t : term.Terms) (lv : alloc.vec.Vec (U32 × Option U32)) (lb : alloc.vec.Vec (U32 × U32))
    (xs : List (U32 × Option U32)) (hlv : lv.val = en.locals.val ++ xs)
    (hw : WorldMatches W { en with t := t, locals := lv, local_binders := lb }) :
    Inv W G Δ { en with t := t, locals := lv, local_binders := lb } :=
  { h with
    world := hw
    frame := { h.frame with }
    extra := { h.extra with
      openLocals := fun lid l hl => by
        obtain ⟨tyExpr, hget, hev⟩ := h.extra.openLocals lid l hl
        refine ⟨tyExpr, ?_, hev⟩
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hget
        change lv.val[l.index]? = _
        rw [hlv, List.getElem?_append_left hlt]
        exact hget } }

#print axioms Inv.withLocals

end Layered.Check
