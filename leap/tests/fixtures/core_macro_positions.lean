/-! Lean's own macros expand its notations, so what they make has its source positions: an error is reported where Lean reports it. -/
/-- @ +1:17...33
error: unsolved goals
⊢ Nat -/
#guard_msgs (positions := true) in
example : Nat := show Nat by skip
/-- @ +1:31...38
error: unsolved goals
⊢ Nat -/
#guard_msgs (positions := true) in
example : Nat := show Nat from by skip
example : Option Nat := show Option Nat by exact (do
    let k ← none
    pure k)
/-- @ +1:33...39
error: Tactic `decide` proved that the proposition
  1 = 2
is false -/
#guard_msgs (positions := true) in
example : 1 = 2 := show 1 = 2 by decide
/-- @ +1:19...37
error: unsolved goals
⊢ False -/
#guard_msgs (positions := true) in
example : 1 = 2 := show 1 = 2 by simp
/-- @ +3:2...5
error: Tactic `rfl` failed: The left-hand side
  0
is not definitionally equal to the right-hand side
  b

case zero
b : Nat
⊢ 0 = b -/
#guard_msgs (positions := true) in
example (a b : Nat) : a = b := show a = b by
  cases a
  rfl
/-- @ +1:43...50
error: unsolved goals
a b : Nat
⊢ a = b -/
#guard_msgs (positions := true) in
example : ∀ a b : Nat, a = b := fun a b => by skip
/-- @ +1:52...55
error: Tactic `rfl` failed: The left-hand side
  []
is not definitionally equal to the right-hand side
  [1]

⊢ [] = [1] -/
#guard_msgs (positions := true) in
example : ([] : List Nat) = [1] := show [] = [1] by rfl
/-- @ +1:41...42
error: don't know how to synthesize placeholder for argument `t`
context:
x : Nat
⊢ Nat -/
#guard_msgs (positions := true) in
example (x : Nat) : Nat := if x = 1 then _ else x
/-- @ +1:26...29
error: Application type mismatch: The argument
  "a"
has type
  String
but is expected to have type
  Nat
in the application
  List.cons "a" -/
#guard_msgs (positions := true) in
example : List Nat := [1, "a", 2]
/-- @ +1:28...29
error: failed to synthesize instance of type class
  OfNat Bool 2
numerals are polymorphic in Lean, but the numeral `2` cannot be used in a context where the expected type is
  Bool
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs (positions := true) in
example : Nat × Bool := (1, 2)
/-- @ +1:36...37
error: Unknown identifier `c` -/
#guard_msgs (positions := true) in
example : Nat := (fun (a, b) => a + c) (1, 2)
/-- @ +1:44...48
error: `simp` made no progress -/
#guard_msgs (positions := true) in
example : ∀ a b : Nat, a = b := by intro a; simp
/-- @ +1:33...38
error: failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
xs : List Nat
⊢ 7 < xs.length -/
#guard_msgs (positions := true) in
example (xs : List Nat) : Nat := xs[7]
/-- @ +1:21...28
error: failed to synthesize instance of type class
  HMul String Nat Nat

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs (positions := true) in
example : Nat := 1 + "a" * 2
/-- @ +1:24...31
error: Unknown identifier `unknown` -/
#guard_msgs (positions := true) in
example : String := s!"{unknown} and {1}"
/-- @ +1:19...26
error: Tactic `assumption` failed

⊢ 1 = 2 -/
#guard_msgs (positions := true) in
example : 1 = 2 := ‹1 = 2›
/-! An instance for ten and more constructors writes `fun () => …`, whose pattern Lean's macro for `()` reads. -/
inductive Many | a (n : Nat) | b (n : Nat) | c | d | e | f | g | h | i (s : String) | j (n : Nat) | k deriving BEq, Repr
#guard (Many.c == Many.c) && !(Many.c == Many.d) && (Many.a 1 == Many.a 1) && !(Many.a 1 == Many.a 2)
def unitPattern : Unit × Nat → Nat | ((), n) => n
#guard unitPattern ((), 3) == 3
