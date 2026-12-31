import Lean

open Lean Elab Term

/-! The section variables of a declaration are elaborated outside of it: `getDeclName?` is `none` (#1632). -/

/-- `Nat` outside a declaration, and `Bool` in one. -/
elab "Outside" : term => return mkConst (if (← getDeclName?).isSome then ``Bool else ``Nat)

variable (n : Outside) [i : Inhabited (Fin n)]

axiom ax : Fin n
theorem thm : n = n := rfl
def value : Fin n := i.default
opaque hidden : Fin n
instance inst : Inhabited (Fin n) := i
instance : Nonempty (Fin n) := ⟨i.default⟩
example : n = n := rfl
inductive Ind | mk (x : Fin n) : Ind
structure Fields where
  x : Fin n
mutual
inductive Left | mk (x : Fin n) : Left
inductive Right | mk (x : Left) : Right
end
mutual
def even : Nat → Fin n | 0 => i.default | k + 1 => odd k
def odd : Nat → Fin n | 0 => i.default | k + 1 => even k
end
#check @ax
#check @thm
#check @value
#check @hidden
#check @Ind.mk
#check @Fields.mk
#check @Right.mk
#check @even
