import Lean
open Lean Elab Command Meta

/-! A command that declares a helper takes a quotation context for it, as every declaration does. The next declaration of the
same name gets another one. -/

/-- Elaborate `c` and count the quotation contexts that it took. -/
elab "contexts " c:command : command => do
  let before := (← get).usedQuotCtxts
  elabCommand c
  let after := (← get).usedQuotCtxts
  logInfo m!"{(after.toList.filter (!before.contains ·)).length}"

set_option linter.all false

/-- info: 1 -/
#guard_msgs in contexts def plain := 1
/-- info: 1 -/
#guard_msgs in contexts syntax "s1" : term
/-- info: 1 -/
#guard_msgs in contexts syntax (name := named) "s2" term : term
/-- info: 1 -/
#guard_msgs in contexts syntax thing := "a" <|> "b"
/-- info: 2 -/
#guard_msgs in contexts declare_syntax_cat dog
/-- info: 2 -/
#guard_msgs in contexts macro "m1" : term => `(1)
/-- info: 1 -/
#guard_msgs in contexts macro_rules | `(s1) => `(1)
/-- info: 3 -/
#guard_msgs in contexts notation "n1" => Nat
/-- info: 3 -/
#guard_msgs in contexts infixl:65 " +i " => HAdd.hAdd
/-- info: 2 -/
#guard_msgs in contexts elab "e1" : term => return mkNatLit 1
/-- info: 1 -/
#guard_msgs in contexts elab_rules : term | `(s2 $_) => return mkNatLit 1
/-- info: 1 -/
#guard_msgs in contexts initialize IO.println ""
/-- info: 2 -/
#guard_msgs in contexts initialize ref1 : IO.Ref Nat ← IO.mkRef 1
/-- info: 1 -/
#guard_msgs in contexts unif_hint (x : Nat) where ⊢ plain ≟ x
/-- info: 1 -/
#guard_msgs in contexts unif_hint hinted (x : Nat) where ⊢ plain ≟ x
/-- info: 1 -/
#guard_msgs in contexts mutual
def m₁ := 1
def m₂ := 2
end

/-- The number of the quotation context in the name of the variable of the function `declName`. -/
def contextOf (declName : Name) : MetaM (Option Nat) := do
  let some (.lam n ..) := (← getConstInfo declName).value? | throwError "{declName} is no function"
  let rec find : Name → Option Nat
    | .str (.num _ n) "_hygCtx" => n
    | .str p _ | .num p _ => find p
    | .anonymous => none
  return find n

macro "hygienic" : term => `(fun x => x)
syntax (name := foo) "fooo" : term
def A.foo : Nat → Nat := hygienic
def B.foo : Nat → Nat := hygienic
def bar : Nat → Nat := hygienic
def A.bar : Nat → Nat := hygienic
/-- info: [some (1890706516), some (1890706517), some (3403126475), some (3403126476)] -/
#guard_msgs in
run_meta logInfo m!"{← [`A.foo, `B.foo, `bar, `A.bar].mapM contextOf}"

/-! A name that ends in a number is hashed as a whole. -/
run_cmd elabCommand (← `(syntax (name := $(mkIdent (.num `Demo 7))) "demo7" : term))
namespace N
run_cmd elabCommand (← `(def $(mkIdent (.num `Demo 7)) : Nat → Nat := hygienic))
end N
/-- info: some (1920373259) -/
#guard_msgs in
run_meta logInfo m!"{← contextOf (.num `N.Demo 7)}"
