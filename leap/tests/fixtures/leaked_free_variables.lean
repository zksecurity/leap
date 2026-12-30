import Lean
open Lean Elab Term

/-! An elaborator that gives out a local variable of its own: each definition whose value has it is refused, and the next
command runs. -/

/-- `id x` for a variable `x` that nobody else has. -/
elab "leaked" : term =>
  Meta.withLocalDeclD `x (mkConst ``Nat) fun x => return mkApp2 (mkConst ``id [1]) (mkConst ``Nat) x

def value : Nat := leaked
theorem proof : 1 = 1 := (fun _ => rfl) leaked
instance inst : Inhabited Nat := ⟨leaked⟩
example : Nat := leaked

def structural : Nat → Nat
  | 0 => leaked
  | n + 1 => structural n

def wellFounded (n : Nat) : Nat := if h : 0 < n then wellFounded (n / 2) else leaked
termination_by n
decreasing_by omega

partial def loops (n : Nat) : Nat := loops (n + leaked)

mutual
def left : Nat → Nat
  | 0 => leaked
  | n + 1 => right n
def right : Nat → Nat
  | 0 => 0
  | n + 1 => left n
end

def withLetRec (n : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => leaked
    | n + 1 => go n
  go n

example : value = value := rfl
#check Nat.succ

def T (_ : Nat) := Nat
def typeAndValue : T leaked := leaked
def typeOnly : T leaked := show Nat from 0
def recursiveType (i : Nat) : T leaked := show Nat from match i with | 0 => 0 | k+1 => recursiveType k
#check Nat.succ
