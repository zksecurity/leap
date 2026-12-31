import Lean

/-! What a declaration keeps of elaborating the section variables again, beside the messages (#1632): the errors of a snapshot task, and
an instance binder whose type is no class then, which refuses the declaration. -/

open Lean Meta Elab Term

elab "Reported" : term => do
  if (← getEnv).contains `marker then
    let act ← Core.wrapAsyncAsSnapshot (fun (_ : Unit) => logError "from a snapshot") none
    Core.logSnapshotTask (.finished none (← act ()))
  return mkConst ``Nat

/-- No class only outside a declaration, once there is `depends`. -/
elab "Depending" : term => do
  if (← getEnv).contains `depends && (← getDeclName?).isNone then
    return mkConst ``Nat
  mkAppM ``Inhabited #[mkConst ``Nat]

section
variable (n : Reported)
axiom marker : True
theorem one : True := trivial
axiom two : True
inductive Three | mk
example : True := trivial
instance : Inhabited Three := ⟨.mk⟩
end

section
variable {F : Type}
local notation "Class" => F
set_option checkBinderAnnotations false
variable [i : Class]
set_option checkBinderAnnotations true
theorem four : True := trivial
axiom five : True
inductive Six | mk
structure Seven where
  n : Nat
end
#check @four
#check @five
#check @Six
#check @Seven

section
variable [i : Depending]
axiom depends : True
theorem eight : True := trivial
axiom nine : True
inductive Ten | mk
structure Eleven where
  n : Nat
example : True := trivial
end
#check @eight
#check @nine
#check @Ten
#check @Eleven
