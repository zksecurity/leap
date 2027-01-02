/-! The tactics that Lean defines as macros, and tactics that elaborate a quotation: what they do, the goals they leave and where their errors are. -/
example (p q : Prop) (h : p → q) (h' : ¬p → q) : q := by
  by_cases p
  · exact h ‹_›
  · exact h' ‹_›
example (p q : Prop) (h : p → q) (h' : ¬p → q) : q := by
  by_cases hp : p
  case pos => exact h hp
  case neg => exact h' hp
/-- @ +1:26...+2:17
error: unsolved goals
case pos
p : Prop
hp : p
⊢ p

case neg
p : Prop
hp : ¬p
⊢ p -/
#guard_msgs (positions := true) in
example (p : Prop) : p := by
  by_cases hp : p
/-- @ +2:11...12
error: Unknown identifier `q`
---
@ +1:26...+2:12
error: unsolved goals
case pos
p : Prop
h✝ : sorry
⊢ p

case neg
p : Prop
h✝ : ¬sorry
⊢ p -/
#guard_msgs (positions := true) in
example (p : Prop) : p := by
  by_cases q
/-- @ +2:15...16
error: Application type mismatch: The argument
  x
has type
  Nat
but is expected to have type
  Prop
in the application
  @dite ?m.4 x -/
#guard_msgs (positions := true) in
example (x : Nat) : x = x := by
  by_cases h : x
  all_goals rfl
example (p : Prop) : p ∨ ¬p := by
  if h : p then exact Or.inl h else exact Or.inr h
example (p : Prop) : p ∨ ¬p := by
  if p then left; assumption else right; assumption
example (p : Prop) : p ∨ ¬p := by
  if h : p then ?a else _
  case a => exact Or.inl h
  exact Or.inr h
/-- @ +2:11...+3:8
error: unsolved goals
p : Prop
h : p
⊢ p ∨ ¬p -/
#guard_msgs (positions := true) in
example (p : Prop) : p ∨ ¬p := by
  if h : p then
    skip
  else
    exact Or.inr h
/-- @ +2:29...30
error: Application type mismatch: The argument
  h
has type
  p
but is expected to have type
  ¬p
in the application
  Or.inr h -/
#guard_msgs (positions := true) in
example (p : Prop) : p ∨ ¬p := by
  if h : p then exact Or.inr h else exact Or.inr h
/-- @ +2:9...10
error: Unknown identifier `q` -/
#guard_msgs (positions := true) in
example (p : Prop) : p ∨ ¬p := by
  if h : q then exact Or.inr h else exact Or.inr h
example (p : Prop) : p ∨ ¬p := by
  if _ : p then left; assumption else right; assumption
example (a b : Nat) (h : a = b) (n : ¬a = b) : b = 5 := by
  exfalso
  exact n h
/-- @ +1:29...+2:9
error: unsolved goals
a : Nat
⊢ False -/
#guard_msgs (positions := true) in
example (a : Nat) : a = 5 := by
  exfalso
/-- @ +3:2...9
error: No goals to be solved -/
#guard_msgs (positions := true) in
example : True := by
  trivial
  exfalso
example (f g : Nat → Nat → Nat) (h : ∀ x y, f x y = g x y) : f = g := by
  funext x y
  exact h x y
example (f g : Nat → Nat → Nat) (h : ∀ x y, f x y = g x y) : f = g := by
  funext
  exact h _ _
example (f g : Nat × Nat → Nat) (h : ∀ x y, f (x, y) = g (x, y)) : f = g := by
  funext ⟨x, y⟩
  exact h x y
/-- @ +2:2...12
error: Tactic `apply` failed: could not unify the conclusion of `@funext`
  ?f = ?g
with the goal
  f x = g x

Note: The full type of `@funext` is
  ∀ {α : Sort ?u.12} {β : α → Sort ?u.11} {f g : (x : α) → β x}, (∀ (x : α), f x = g x) → f = g

f g : Nat → Nat
x : Nat
⊢ f x = g x -/
#guard_msgs (positions := true) in
example (f g : Nat → Nat) : f = g := by
  funext x y
/-- @ +2:2...10
error: Tactic `apply` failed: could not unify the conclusion of `@funext`
  ?f = ?g
with the goal
  a = b

Note: The full type of `@funext` is
  ∀ {α : Sort ?u.6} {β : α → Sort ?u.5} {f g : (x : α) → β x}, (∀ (x : α), f x = g x) → f = g

a b : Nat
⊢ a = b -/
#guard_msgs (positions := true) in
example (a b : Nat) : a = b := by
  funext x
example (a b : Nat) (h : a = b) : a = b := by
  funext
  exact h
example : ∃ n : Nat, n = 3 := by
  exists 3
example : ∃ n m : Nat, n = m + 1 := by
  exists 3, 2
example : ∃ n : Nat, n * n = n + 6 := by
  exists 3
/-- @ +2:9...12
error: Application type mismatch: The argument
  "a"
has type
  String
but is expected to have type
  Nat
in the application
  Exists.intro "a"
---
@ +1:30...+2:12
error: unsolved goals
⊢ sorry = 4 -/
#guard_msgs (positions := true) in
example : ∃ n : Nat, n = 4 := by
  exists "a"
/-- @ +1:30...+2:10
error: unsolved goals
⊢ 3 = 4 -/
#guard_msgs (positions := true) in
example : ∃ n : Nat, n = 4 := by
  exists 3
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  next => exact hp
  next => exact hq
example : ∀ a b : Nat, a = b → b = a := by
  intros
  next a b h => exact h.symm
/-- @ +3:9...16
error: unsolved goals
a✝ b✝ : Nat
h : a✝ = b✝
⊢ b✝ = a✝ -/
#guard_msgs (positions := true) in
example : ∀ a b : Nat, a = b → b = a := by
  intros
  next h => skip
/-- @ +2:13...15
error: too many variable names provided
---
@ +2:16...19
error: Tactic `rfl` failed: Expected the goal to be a binary relation

Hint: Reflexivity tactics can only be used on goals of the form `x ~ x` or `R x x`

⊢ ∀ (a : Nat), a = a -/
#guard_msgs (positions := true) in
example : ∀ a : Nat, a = a := by
  next a b c => rfl
/-- @ +4:12...14
error: too many variable names provided
---
@ +4:28...30
error: Unknown identifier `h'` -/
#guard_msgs (positions := true) in
example (p : Prop) : p ∨ ¬p := by
  next =>
    by_cases h : p
    next h' => exact Or.inl h'
    next => exact Or.inr ‹_›
theorem named (p : Prop) (f g : Nat → Nat) (h : p → f = g) (h' : ¬p → ∀ x, f x = g x) : ∃ k, k = 0 ∧ f = g := by
  exists 0
  refine ⟨rfl, ?_⟩
  by_cases c : p
  next => exact h c
  · funext x
    if d : x = 0 then subst d; exact h' c 0 else exact h' c x
/-- @ +1:0...6
info: theorem named : ∀ (p : Prop) (f g : Nat → Nat), (p → f = g) → (¬p → ∀ (x : Nat), f x = g x) → ∃ k, k = 0 ∧ f = g :=
fun p f g h h' =>
  Exists.intro 0 ⟨rfl, if c : p then h c else funext fun x => if d : x = 0 then Eq.symm d ▸ h' c 0 else h' c x⟩ -/
#guard_msgs (positions := true) in
#print named
/-- @ +1:0...6
info: 'named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (positions := true) in
#print axioms named
namespace Classical.Classical
open Classical
theorem propDecidable : True := trivial
example (p q : Prop) (h : p → q) (h' : ¬p → q) : q := by
  by_cases hp : p
  · exact h hp
  · exact h' hp
end Classical.Classical
section
macro_rules
  | `(tactic| exfalso) => `(tactic| fail "mine")
/-- @ +1:19...+2:9
error: unsolved goals
⊢ False -/
#guard_msgs (positions := true) in
example : False := by
  exfalso
end
/-- @ +3:36...37
error: Application type mismatch: The argument
  h
has type
  q
but is expected to have type
  p
in the application
  Or.inr h -/
#guard_msgs (positions := true) in
example (p q : Prop) (h : p ∨ q) : q ∨ p := by
  match h with
  | .inl h | .inr h => exact Or.inr h
/-- @ +2:2...7
error: Missing cases:
(Or.inr _) -/
#guard_msgs (positions := true) in
example (p q : Prop) (h : p ∨ q) : q ∨ p := by
  match h with
  | .inl h => exact Or.inr h
/-- @ +3:11...+4:28
error: unsolved goals
p q : Prop
h✝ : p ∨ q
h : p
⊢ q ∨ p -/
#guard_msgs (positions := true) in
example (p q : Prop) (h : p ∨ q) : q ∨ p := by
  match h with
  | .inl h => skip
  | .inr h => exact Or.inl h
/-- @ +6:2...13
trace: case match_1
p q : Prop
h✝ : p ∨ q
h : q
⊢ q ∨ p -/
#guard_msgs (positions := true) in
example (p q : Prop) (h : p ∨ q) : q ∨ p := by
  match h with
  | .inl h => ?a
  | .inr h => _
  case a => exact Or.inr h
  trace_state
  case match_1 => exact Or.inl h
/-- @ +2:2...7
error: Missing cases:
(Nat.succ _)
---
@ +1:29...+3:10
error: unsolved goals
n : Nat
⊢ 0 = 0 -/
#guard_msgs (positions := true) in
example (n : Nat) : n = n := by
  match n with
  | 0 => _
/-- @ +4:20...27
error: invalid `▸` notation, expected result type of cast is 
  k = k
however, the equality 
  h
of type 
  n = k.succ
does not contain the expected result type on either the left or the right hand side -/
#guard_msgs (positions := true) in
example (n : Nat) : n = n := by
  match h : n with
  | 0 => rfl
  | k + 1 => exact (h ▸ rfl : k = k)
/-- @ +3:4...5
error: Not enough patterns in match alternative: Expected 2, but found 1:
  0 -/
#guard_msgs (positions := true) in
example (n : Nat) : n = n := by
  match n, "a" with
  | 0 => rfl
  | k + 1, _ => rfl
/-- @ +3:2...9
error: Type mismatch
  a
has type
  p
but is expected to have type
  q -/
#guard_msgs (positions := true) in
example (p q : Prop) : p ∧ q → q := by
  intro ⟨a, b⟩
  exact a
/-- @ +2:8...17
error: Invalid `⟨...⟩` notation: The expected type `q` is not an inductive type

Note: This notation can only be used when the expected type is an inductive type with a single constructor
---
@ +3:2...9
error: No goals to be solved -/
#guard_msgs (positions := true) in
example (p q : Prop) : p ∧ q → q := by
  intro ⟨a, b, c⟩
  exact b
/-- @ +2:2...+3:28
error: Missing cases:
(Or.inr _) -/
#guard_msgs (positions := true) in
example (p q : Prop) : p ∨ q → q ∨ p := by
  intro
  | .inl h => exact Or.inr h
/-- @ +4:11...18
error: unsolved goals
p q : Prop
x✝ : p ∨ q
h : q
⊢ q ∨ p -/
#guard_msgs (positions := true) in
example (p q : Prop) : p ∨ q → q ∨ p := by
  intro
  | .inl h => exact Or.inr h
  | .inr h => skip
/-- @ +3:2...9
error: Type mismatch
  a
has type
  p
but is expected to have type
  q -/
#guard_msgs (positions := true) in
example (p q : Prop) : p ∧ q → q := by
  rintro ⟨a, b⟩
  exact a
/-- @ +2:9...18
error: Tactic `rcases` failed: `right✝ : q` is not an inductive datatype -/
#guard_msgs (positions := true) in
example (p q : Prop) (h : p ∧ q) : q := by
  obtain ⟨a, b, c⟩ := h
  exact a
/-- @ +3:2...9
error: Type mismatch
  a
has type
  p
but is expected to have type
  q -/
#guard_msgs (positions := true) in
example (p q : Prop) (h : p ∧ q) : q := by
  have ⟨a, b⟩ := h
  exact a
/-- @ +2:2...16
error: type class instance expected
  True -/
#guard_msgs (positions := true) in
example : True := by
  infer_instance
/-- @ +3:8...21
error: type class instance expected
  α -/
#guard_msgs (positions := true) in
example (α : Type) : α → α := by
  intro x
  exact inferInstance
