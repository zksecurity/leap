import Aeneas

/-! Commands that tasks elaborate while the module goes on (#1680). -/

later slow_cmd
def one := 1
theorem two (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · exact hq
/-- info: [slow] -/
#guard_msgs in
finished

-- The task elaborates terms before and after the declarations that come meanwhile.
later #check (slowly (fun (n : Nat) (h : 0 < n) => Nat.succ_le_of_lt h) : ∀ n : Nat, 0 < n → 1 ≤ n)
def three (k : Nat) : Nat :=
  let rec go : Nat → Nat | 0 => k | l+1 => go l + 1
  go 2
theorem four (a b : Nat) (h : a = b) : b = a := by
  subst h
  rfl
finished

later example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  slow_tac
  · exact hp
  · exact hp
def five := three 5
/-- info: 7 -/
#guard_msgs in
#eval five
finished

-- Two at the same time, and none left at the end.
later #check (slowly 1 : Nat)
later slow_cmd
def six : { n : Nat // n = 6 } := ⟨6, by decide⟩
def seven := six.1 + 1
finished
later slow_cmd
def eight := seven + 1
#print axioms two
