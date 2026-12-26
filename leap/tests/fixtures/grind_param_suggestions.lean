import Lean

namespace GrindParam
opaque f : Nat → Nat
opaque g : Nat → Nat
axiom single (x : Nat) : f x = x
axiom eitherSide (x : Nat) : f x = g x
axiom noPattern (x : Nat) : x = x

-- Either side gives a pattern. The default modifier wins, with no ! when both modes agree.
open Lean Meta Grind in
#guard_msgs in
run_meta do
  let prios ← getGlobalSymbolPriorities
  let expected ← mkEMatchTheoremForDecl ``eitherSide (.default false) prios
  let selected ← mkEMatchTheoremAndSuggest (mkIdent ``eitherSide) ``eitherSide prios false (isParam := true)
  unless selected.kind.isDefault && !selected.minIndexable &&
      selected.patterns == expected.patterns && selected.proof == expected.proof do
    throwError "unexpected parameter selection"

#guard_msgs in
example (x : Nat) : f x = g x := by grind [eitherSide]

#guard_msgs in
example (x : Nat) : f x = x := by grind [!single]

/--
info: Try these:
  [apply] . eitherSide for pattern: [f #0]
  [apply] =_ eitherSide for pattern: [g #0]
-/
#guard_msgs in
set_option grind.param.codeAction true in
example (x : Nat) : f x = g x := by grind [eitherSide]

/--
info: Try this:
  [apply] !. single for pattern: [f #0]
-/
#guard_msgs in
set_option grind.param.codeAction true in
example (x : Nat) : f x = x := by grind [!single]

/-- error: invalid `grind` theorem, failed to find a usable pattern using different modifiers -/
#guard_msgs in
example (x : Nat) : f x = x := by grind [noPattern]

/--
info: Try these:
  [apply] [grind =] for pattern: [f #0]
  [apply] [grind =_] for pattern: [g #0]
-/
#guard_msgs in
attribute [grind] eitherSide

-- Both indexability modes succeed with different patterns. The first wins.
axiom reverseSingleton (x : Nat) : List.reverse [x] = [x]

#guard_msgs in
open Lean Meta Grind in
run_meta do
  let prios ← getGlobalSymbolPriorities
  let lhs ← mkEMatchTheoremForDecl ``reverseSingleton (.default false) prios (minIndexable := true)
  let rhs ← mkEMatchTheoremForDecl ``reverseSingleton (.default false) prios (minIndexable := false)
  unless lhs.patterns != rhs.patterns do throwError "expected different patterns"
  let picked ← mkEMatchTheoremAndSuggest (mkIdent ``reverseSingleton) ``reverseSingleton prios false (isParam := true)
  unless picked.kind.isDefault && picked.minIndexable &&
      picked.patterns == lhs.patterns && picked.proof == lhs.proof do
    throwError "expected the first of two different patterns"

#guard_msgs in
example (x : Nat) : List.reverse [x] = [x] := by grind [reverseSingleton]

/--
info: Try these:
  [apply] !. reverseSingleton for pattern: [@List.cons `[Nat] #0 `[[]]]
  [apply] . reverseSingleton for pattern: [@List.reverse `[Nat] (@List.cons `[Nat] #0 `[[]])]
-/
#guard_msgs in
set_option grind.param.codeAction true in
example (x : Nat) : List.reverse [x] = [x] := by grind [reverseSingleton]

end GrindParam
