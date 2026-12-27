import Lean
open Lean Elab Command Meta Tactic

namespace NestedCommandMVarReset

class MyBI (P : Type u)
class MyEmbed (P1 P2 : Type u) [MyBI P1] [MyBI P2]

inductive MyIO | in | out
@[reducible] def mySemi (_ : MyIO) (α : Sort u) : Sort u := α

class MyFrom (io : MyIO) {P1 : mySemi io (Type u)} {P2 : Type u} {α : outParam (Type u)}
    [mySemi io (MyBI P1)] [MyBI P2] (M : mySemi io Nat) (φ : outParam Prop) (sel : outParam α) (x : P2) (y : outParam P1)

syntax (name := my_synth) "#my_synth " term : command
@[command_elab my_synth]
def mySynthElab : CommandElab
  | `(#my_synth $t) =>
    withoutModifyingEnv <| Command.runTermElabM fun _ => Term.withDeclName `_my_synth do
      let mc0 ← getMCtx
      let _ ← Term.elabTerm t none
      let mc1 ← getMCtx
      logInfo m!"c0={mc0.mvarCounter} c1={mc1.mvarCounter}"
  | _ => throwUnsupportedSyntax

macro "pair_example " p1:ident p2:ident : command => `(
  example (p : $p1) : $p1 := p
  #my_synth MyFrom (P1 := $p1) .out _ _ (sorry : $p2) (sorry : $p1) _
)

macro "pair_thm " name:ident p1:ident p2:ident : command => `(
  theorem $name (p : $p1) : $p1 = $p1 := rfl
  #my_synth MyFrom (P1 := $p1) .out _ _ (sorry : $p2) (sorry : $p1) _
)

macro "pair_synth " p1:ident p2:ident : command => `(
  #my_synth MyFrom (P1 := $p1) .out _ _ (sorry : $p2) (sorry : $p1) _
  #my_synth MyFrom (P1 := $p1) .out _ _ (sorry : $p2) (sorry : $p1) _
)

macro "pair_fail_then_synth " p1:ident p2:ident : command => `(
  variable (n : Nat) in #check (n : String)
  #my_synth MyFrom (P1 := $p1) .out _ _ (sorry : $p2) (sorry : $p1) _
)

section S
set_option linter.unusedSectionVars false
variable {P1 P2 : Type u} [MyBI P1] [MyBI P2] [MyEmbed P1 P2]

-- Top-level `variable` followed by `#my_synth`.
section
variable (p : P1)
/-- info: c0=2 c1=9 -/
#guard_msgs in
#my_synth MyFrom (P1 := P1) .out _ _ p p _
end

-- `variable ... in` without `#guard_msgs`.
variable (p : P1) in
#my_synth MyFrom (P1 := P1) .out _ _ p p _

-- Forwarded `variable ... in` under `#guard_msgs` (the Iris `IrisTest.Embedding` shape).
/-- info: c0=2 c1=9 -/
#guard_msgs in
variable (p : P1) in
#my_synth MyFrom (P1 := P1) .out _ _ p p _

-- Macro-expanded command sequences: `example`, `theorem`, and two Lean commands,
-- both top-level and forwarded under `#guard_msgs`.
pair_example P1 P2

/-- info: c0=2 c1=9 -/
#guard_msgs in
pair_example P1 P2

pair_thm pairThm1 P1 P2

/-- info: c0=2 c1=9 -/
#guard_msgs in
pair_thm pairThm2 P1 P2

pair_synth P1 P2

/--
info: c0=2 c1=9
---
info: c0=2 c1=9
-/
#guard_msgs in
pair_synth P1 P2

-- Exception logged after a nested command throws over a local variable (`#check (n : String)`).
/--
error: Type mismatch
  n
has type
  Nat
but is expected to have type
  String
-/
#guard_msgs in
variable (n : Nat) in #check (n : String)

-- Macro expanding to a failing `#check` over a local followed by `#my_synth` under `#guard_msgs`.
/--
error: Type mismatch
  n✝
has type
  Nat
but is expected to have type
  String
---
info: c0=2 c1=9
-/
#guard_msgs in
pair_fail_then_synth P1 P2

end S

-- Tactic calling `liftCommandElabM (elabCommand ...)` in the middle of a universe-polymorphic
-- proof with an open goal must preserve the outer declaration's universe params and goal state.
elab "lift_open_nat" : tactic => do
  let cmd ← `(open Nat)
  liftCommandElabM (Command.elabCommand cmd)

elab "lift_open_nat_in" : tactic => do
  let cmd ← `(open Nat in #check (0 : Nat))
  liftCommandElabM (Command.elabCommand cmd)

theorem liftOpenPreservesPolyGoal.{u} {α : Type u} (x : α) : x = x := by
  lift_open_nat
  rfl

/-- info: 0 : Nat -/
#guard_msgs in
theorem liftOpenInPreservesPolyGoal.{u} {α : Type u} (x : α) : x = x := by
  lift_open_nat_in
  rfl

end NestedCommandMVarReset
