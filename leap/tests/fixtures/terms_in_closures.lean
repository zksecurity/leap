import Aeneas
set_option linter.unusedVariables false

def a (b : Bool) := lean_do if b then return (1 : Nat) else { result_type; return 2 } : StateM Nat _
def b (b : Bool) := lean_do if b then { result_type; return (1 : Nat) } else { result_type; return 2 } : StateM Nat _
def c (b : Bool) := lean_do if h : b then return (1 : Nat) else { result_type; return 2 } : StateM Nat _
def d (b : Bool) := lean_do if b then return (1 : Nat) else if !b then { result_type; return 2 } else { result_type; return 3 } : StateM Nat _
def e (b : Bool) := lean_do match b with | true => return (1 : Nat) | false => { result_type; return 2 } : StateM Nat _
def f (b : Bool) := lean_do if b then return (1 : Nat) else result_type : StateM Nat _
def g (b : Bool) := lean_do try return (1 : Nat) catch _ => { result_type; return 2 } : IO _

example : (captured : Nat) = 2 := rfl
