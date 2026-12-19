import Layered.Check.QuotientDecls
import Layered.Check.CallFacts
import Layered.Check.FlushFrames
import Layered.Check.PooledNameRows
import Layered.Check.FlushBinds

/-!
# Closed Declarations across the Calls that Install Nothing

The builders and `flush` add no row. A builder grows the term store or interns a name, so every root keeps what
it reads and every spelling stays; `flush` keeps the cells, the declarations and the name tables, and its
submission only empties the owner table. So the declarations, the marks and their literal support stay closed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem ClosedB.mono_declared {P Q : U32 → Prop} {nodes : Nat → Option expr_ast.Node}
    {deps : node_memo.NodeMemo Bool} {todo : List U32} (h : ClosedB P nodes deps todo) (hpq : ∀ n, P n → Q n) :
    ClosedB Q nodes deps todo :=
  ⟨fun u x hm hx => (h.closed u x hm hx).imp id fun ⟨h1, h2⟩ => ⟨fun n hn => hpq n (h1 n hn), h2⟩, h.present, h.tail⟩

end Layered.Check
