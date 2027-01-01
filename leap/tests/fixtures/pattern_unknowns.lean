/-! The errors of refused patterns number their different unknowns differently, as Lean does. -/
inductive V (α : Type) : Nat → Type | nil : V α 0 | cons {n : Nat} (a : α) (v : V α n) : V α (n + 1)
/-- error: Type mismatch
  V.cons ?m.6 (V.cons ?m.9 V.nil)
has type
  V ?m.10 (0 + 1 + 1)
but is expected to have type
  V Bool x -/
#guard_msgs in
def nested : (n : Nat) → V Bool n → Nat
  | x, .cons _ (.cons _ .nil) => 1
  | _, _ => 3
/-- error: Type mismatch
  ?m.3 :: ?m.4
has type
  List ?m.2
but is expected to have type
  Nat -/
#guard_msgs in
def list : Nat → Nat
  | List.cons _ _ => 1
/-- error: Application type mismatch: The argument
  (?m.5, ?m.6)
has type
  ?m.3 × ?m.4
but is expected to have type
  Nat
in the application
  Prod.mk (?m.5, ?m.6) -/
#guard_msgs in
def pair (p : Nat × Nat) : Nat := match p with
  | (Prod.mk _ _, _) => 1
