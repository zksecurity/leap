module
import T.Parser
import T.Use
public meta import Lean
open Lean
@[macro bow] public meta def expandBow : Macro := fun s => return (s.find? (·.isOfKind `num)).getD s
theorem bowed : (bow∘ ⋈⋈ 3) = 3 := rfl
