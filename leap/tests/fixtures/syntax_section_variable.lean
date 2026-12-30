import Lean
open Lean Elab Command Term
set_option linter.all false

/-! Syntax definitions that use a section variable, directly and inside a `let rec` (#1210), or a leaked variable: each is refused, and the next
command runs. -/

section
variable (n : Nat)
elab "byCapture" : term => return mkNatLit n
#check Nat.succ
elab "byAux" : term => do
  let rec f : Nat → Nat
    | 0 => n
    | Nat.succ k => f k + 1
  return mkNatLit (f 3)
#check Nat.succ
end

/-- `id x` for a variable `x` that nobody else has. -/
elab "leaked" : term =>
  Meta.withLocalDeclD `x (mkConst ``Nat) fun x => return mkApp2 (mkConst ``id [1]) (mkConst ``Nat) x
elab "testLeak" : term => return mkNatLit leaked
#check Nat.succ
