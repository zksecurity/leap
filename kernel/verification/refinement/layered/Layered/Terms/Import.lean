import Layered.Terms.Abstract
import Layered.Terms.Builders

/-!
# Importing Export Nodes (`term.rs`: `import_node_with_hints`)

The NDJSON reader builds expression nodes with `Terms::import_node_with_hints`, which is
`Storage::import`: `Storage::node` on a node whose universe levels lie in the level arena, sharing
leaves through the hint table when asked to. It keeps the store invariant and returns a handle
decoding to the node's raw term.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms




end Layered.Terms
