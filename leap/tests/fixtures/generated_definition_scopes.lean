import Lean
/-! The definitions that `macro_rules`, `macro`, `elab_rules`, `elab` and `notation` make have the macro scopes that
elaborating Lean's syntax of them gives (#969). -/
open Lean Elab Command

syntax "my_rules " term : term
macro_rules | `(my_rules $x) => `($x + 1)
macro_rules
  | `(my_rules 0) => `(1)
  | `(my_rules ($x)) => do
    let y ← `(fun z => z + $x)
    `($y 1)
macro_rules (kind := termMy_rules_) | _stx => Macro.throwUnsupported
macro "my_macro " x:term : term => `($x + 2)
macro "my_many " xs:ident* : command => `(variable {$xs* : Nat})
macro "my_do " x:term : tactic => do
  let t ← `(tactic| exact $x)
  return t
syntax "my_elab " term : term
elab_rules : term | `(my_elab $x) => Term.elabTerm x none
elab_rules : term <= ty | `(my_elab $x) => Term.elabTerm x ty
elab "my_term " x:term : term => Term.elabTerm x none
elab "my_typed " x:term : term <= ty => Term.elabTerm x ty
elab "my_tactic " x:term : tactic => do Tactic.evalTactic (← `(tactic| exact $x))
elab "my_command " x:ident : command => do logInfo x
notation "my_notation " x => Nat.succ x
infixl:65 " my_plus " => Nat.add
local notation "my_local" => Nat.zero

/-- The binders of `e` with macro scopes, in order. -/
partial def scopes (e : Expr) : Array (Name × List MacroScope) := (go e |>.run #[]).2 where
  go (e : Expr) : StateM (Array (Name × List MacroScope)) Unit := do
    let bound (n : Name) := if n.hasMacroScopes then modify (·.push (n.eraseMacroScopes, (extractMacroScopes n).scopes)) else pure ()
    match e with
    | .lam n t b _ | .forallE n t b _ => bound n; go t; go b
    | .letE n t v b _ => bound n; go t; go v; go b
    | .app f a => go f; go a
    | .mdata _ e | .proj _ _ e => go e
    | _ => pure ()

/-- The scopes in the generated definitions whose names have `part`. -/
def showGenerated (part : String) : CommandElabM Unit := do
  let env ← getEnv
  let mut made : Array (String × Expr) := #[]
  for (n, c) in env.constants.map₂.toList do
    let (.str _ s, some v) := (n, c.value?) | continue
    unless s.startsWith "_aux_" && (part.isEmpty || (s.splitOn part).length > 1) do continue
    -- The names without the module's.
    let inPrivate := s!"_private_{(← getMainModule).toString.replace "." "_"}_0_"
    made := made.push (("___".intercalate ((s.splitOn "___").drop 1)).replace inPrivate "", v)
  for (n, v) in made.qsort (·.1 < ·.1) do
    logInfo s!"{n}: {scopes v}"

/--
info: elabRules_commandMy_command__1: #[(x, [5]), (__discr, [9]), (__discr, [12]), (__discr, [13]), (x, [2]), (__discr, [15])]
---
info: elabRules_tacticMy_tactic__1: #[(x, [5]), (__discr, [9]), (__discr, [12]), (__discr, [13]), (x, [2]), (info, [60]), (scp, [60]), (quotCtx, [60]), (__do_lift, [54, 0]), (__discr, [15])]
---
info: elabRules_termMy_elab__1: #[(stx, [3]), (x, [6]), (__discr, [8]), (__discr, [11]), (__discr, [12]), (__discr, [14])]
---
info: elabRules_termMy_elab__2: #[(stx, [3]), (expectedType?, [3]), (__discr, [12]), (__discr, [15]), (__discr, [16]), (__discr, [18])]
---
info: elabRules_termMy_term__1: #[(stx, [7]), (x, [6]), (__discr, [8]), (__discr, [11]), (__discr, [12]), (x, [2]), (__discr, [14])]
---
info: elabRules_termMy_typed__1: #[(stx, [7]), (expectedType?, [7]), (__discr, [12]), (__discr, [15]), (__discr, [16]), (x, [2]), (__discr, [18])]
---
info: macroRules_commandMy_many__1: #[(x, [5]), (__discr, [9]), (__discr, [12]), (__discr, [13]), (x, [2]), (info, [58]), (scp, [58]), (quotCtx, [58]), (__discr, [15])]
---
info: macroRules_tacticMy_do__1: #[(x, [5]), (__discr, [9]), (__discr, [12]), (__discr, [13]), (x, [2]), (info, [61]), (scp, [61]), (quotCtx, [61]), (__discr, [15])]
---
info: macroRules_termMy_local_1: #[(x, [5]), (__discr, [9]), (__discr, [12]), (info, [43]), (scp, [43]), (quotCtx, [43]), (__discr, [14])]
---
info: macroRules_termMy_macro__1: #[(x, [5]), (__discr, [9]), (__discr, [12]), (__discr, [13]), (x, [2]), (info, [55]), (scp, [55]), (quotCtx, [55]), (__discr, [15])]
---
info: macroRules_termMy_notation__1: #[(x, [5]), (__discr, [9]), (__discr, [12]), (__discr, [13]), (info, [48]), (scp, [48]), (quotCtx, [48]), (__discr, [15])]
---
info: macroRules_termMy_rules__1: #[(x, [5]), (__discr, [9]), (__discr, [12]), (__discr, [13]), (info, [47]), (scp, [47]), (quotCtx, [47]), (__discr, [15])]
---
info: macroRules_termMy_rules__2: #[(x, [5]), (__discr, [9]), (__discr, [13]), (__discr, [14]), (rhs, [16]), (x, [65]), (x, [65]), (rhs, [15]), (info, [255]), (scp, [255]), (quotCtx, [255]), (info, [335]), (scp, [335]), (quotCtx, [335]), (info, [81]), (scp, [81]), (quotCtx, [81]), (__discr, [18]), (__discr, [19]), (__discr, [20]), (__discr, [21]), (__discr, [22]), (__discr, [23]), (__discr, [24]), (__discr, [26]), (__discr, [27]), (__discr, [28]), (__discr, [30]), (__discr, [31]), (__discr, [32]), (__discr, [34]), (__discr, [35]), (__discr, [36]), (__discr, [38]), (__discr, [40])]
---
info: macroRules_term_My_plus__1: #[(x, [5]), (__discr, [9]), (__discr, [12]), (__discr, [13]), (__discr, [14]), (rhs, [3]), (lhs, [3]), (info, [61]), (scp, [61]), (quotCtx, [61]), (__discr, [16])]
---
info: termMy_rules__termMy_rules__1: #[]
---
info: unexpand_Nat_add_1: #[(x, [5]), (__discr, [9]), (__discr, [12]), (__discr, [13]), (__discr, [14]), (__discr, [15]), (rhs, [3]), (lhs, [3]), (f, [4]), (info, [96]), (scp, [96]), (quotCtx, [96]), (__discr, [17]), (__discr, [19]), (__discr, [20]), (__discr, [22])]
---
info: unexpand_Nat_succ_1: #[(x, [5]), (__discr, [9]), (__discr, [12]), (__discr, [13]), (__discr, [14]), (f, [2]), (info, [83]), (scp, [83]), (quotCtx, [83]), (__discr, [16]), (__discr, [18]), (__discr, [19]), (__discr, [21])]
---
info: unexpand_Nat_zero_1: #[(x, [5]), (__discr, [9]), (f, [2]), (info, [37]), (scp, [37]), (quotCtx, [37]), (__discr, [13])]
-/
#guard_msgs in
run_cmd showGenerated ""

example : (my_rules (3)) = 4 := rfl
example : (my_macro 1) = 3 := rfl
example : (my_term 1) = 1 := rfl
example : (my_typed 1 : Nat) = 1 := rfl
example : (my_notation 1) = 2 := rfl
example : 1 = 1 := by my_do rfl
example : 1 = 1 := by my_tactic rfl
#check 1 my_plus 2
#check my_notation 1
#check my_local
my_command hello
my_many a b
#check a + b

/-! The name of a `_` binder comes after the types of the binders before it. -/
def second : Nat → Nat → Nat := fun a _ => a
def first : Nat → Nat → Nat := fun _ a => a
def both : Nat → Nat → Nat := fun (_ : Nat) _ => 1
def named : Nat → Nat → Nat → Nat := fun (a b : Nat) _ => a + b
def all : Prop := ∀ (_ : Nat) (_ _ : Nat), True
def bound := fun (_ _ : Nat) => ∃ _ _ : Nat, True
/--
info: second: #[(x, [12])]
---
info: first: #[(x, [11])]
---
info: both: #[(x, [11]), (x, [13])]
---
info: named: #[(x, [15])]
---
info: all: #[(x, [7]), (x, [9]), (x, [10])]
---
info: bound: #[(x, [7]), (x, [9]), (x, [18]), (x, [25])]
-/
#guard_msgs in
run_cmd do
  for n in [``second, ``first, ``both, ``named, ``all, ``bound] do
    logInfo s!"{n}: {scopes ((← getEnv).find? n |>.get!.value!)}"

/-! The variables of a section are elaborated before each generated definition, and a notation's right-hand side is checked
where it is quoted. -/
section
variable (n m : Nat) {α : Type} [Inhabited α]
macro "sec_macro " x:term : term => `($x + 1)
elab "sec_term " x:term : term => Term.elabTerm x none
notation "sec_notation " x => Nat.succ x
notation "sec_unfolds " x => Nat.zero + x
local notation "sec_variable " x => n + x
local infixl:65 " +sec " => fun a b => a + b + m
/--
info: elabRules_termSec_term__1: #[(stx, [15]), (x, [14]), (__discr, [16]), (__discr, [19]), (__discr, [20]), (x, [2]), (__discr, [22])]
---
info: macroRules_termSec_macro__1: #[(x, [13]), (__discr, [17]), (__discr, [20]), (__discr, [21]), (x, [2]), (info, [63]), (scp, [63]), (quotCtx, [63]), (__discr, [23])]
---
info: macroRules_termSec_notation__1: #[(x, [13]), (__discr, [17]), (__discr, [20]), (__discr, [21]), (info, [56]), (scp, [56]), (quotCtx, [56]), (__discr, [23])]
---
info: macroRules_termSec_unfolds__1: #[(x, [13]), (__discr, [17]), (__discr, [20]), (__discr, [21]), (info, [57]), (scp, [57]), (quotCtx, [57]), (__discr, [23])]
---
info: macroRules_termSec_variable__1: #[(x, [13]), (__discr, [17]), (__discr, [20]), (__discr, [21]), (info, [65]), (scp, [65]), (quotCtx, [65]), (__discr, [23])]
---
info: macroRules_term_+sec__1: #[(x, [13]), (__discr, [17]), (__discr, [20]), (__discr, [21]), (__discr, [22]), (rhs, [3]), (lhs, [3]), (info, [79]), (scp, [79]), (quotCtx, [79]), (__discr, [24])]
-/
#guard_msgs in
run_cmd showGenerated "ec_"
example : (sec_variable 1) = n + 1 := rfl
end
notation "checked_unfolds " x => Nat.zero + x
notation "checked_paren " x => (Nat.add x x)
set_option quotPrecheck false
notation "unchecked_unfolds " x => Nat.zero + x
notation "unchecked_paren " x => (Nat.add x x)
set_option quotPrecheck true
/--
info: macroRules_termChecked_paren__1: #[(x, [7]), (__discr, [11]), (__discr, [14]), (__discr, [15]), (info, [51]), (scp, [51]), (quotCtx, [51]), (__discr, [17])]
---
info: macroRules_termChecked_unfolds__1: #[(x, [7]), (__discr, [11]), (__discr, [14]), (__discr, [15]), (info, [51]), (scp, [51]), (quotCtx, [51]), (__discr, [17])]
---
info: macroRules_termUnchecked_paren__1: #[(x, [7]), (__discr, [11]), (__discr, [14]), (__discr, [15]), (info, [50]), (scp, [50]), (quotCtx, [50]), (__discr, [17])]
---
info: macroRules_termUnchecked_unfolds__1: #[(x, [7]), (__discr, [11]), (__discr, [14]), (__discr, [15]), (info, [50]), (scp, [50]), (quotCtx, [50]), (__discr, [17])]
-/
#guard_msgs in
run_cmd showGenerated "hecked_"

/-! A notation that fails its check has no rule. -/
/--
error: Unknown identifier `unknownFunction` at quotation precheck

Note: You can use `set_option quotPrecheck false` to disable this check.
-/
#guard_msgs in
notation "refused " x => unknownFunction x
/--
error: elaboration function for `termRefused_` has not been implemented
  refused 1
-/
#guard_msgs in
#check refused 1
