/-! A declaration's own universe names, and those its header bound, are known in its header and body, not in what is elaborated after it: termination
measures and proofs, `where finally`, monotonicity proofs. The names of a scope are known in a termination measure. -/
universe s
/-- error: unknown universe level `w` -/
#guard_msgs in
def f1.{w} (α : Type w) (n : Nat) : Nat := if h : n = 0 then 0 else f1 α (n - 1)
termination_by (fun (_ : Type w) => n) α
/-- error: unknown universe level `w`
---
error: (kernel) declaration has metavariables 'f2'
---
error: (kernel) declaration has metavariables 'f2.eq_def' -/
#guard_msgs in
noncomputable def f2.{w} (α : Type w) (n : Nat) : Nat := if h : n = 0 then 0 else f2 α (n - 1)
termination_by n
decreasing_by have : ∀ _ : Type w, True := fun _ => trivial; omega
def f3 (α : Type s) (n : Nat) : Nat := if h : n = 0 then 0 else f3 α (n - 1)
termination_by (fun (_ : Type s) => n) α
/-- error: unknown universe level `w` -/
#guard_msgs in
def f4 (α : Type w) (n : Nat) : Nat := if h : n = 0 then 0 else f4 α (n - 1)
termination_by (fun (_ : Type w) => n) α
/-- warning: Variable name `α` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _α

Note: This linter can be disabled with `set_option linter.unusedVariables false` -/
#guard_msgs in
theorem f5.{w} (α : Type w) (n : Nat) : n = n := by rfl
/-- error: unknown universe level `w` -/
#guard_msgs in
theorem f6.{w} (α : Type w) : ∃ β : Type w, β = α := ⟨?a, ?b⟩
where finally
  case a => exact (α : Type w)
  case b => rfl
/-- error: unknown universe level `w` -/
#guard_msgs in
mutual
noncomputable def g1.{w} (α : Type w) (n : Nat) : Nat := if h : n = 0 then 0 else g2 α (n - 1)
termination_by (fun (_ : Type w) => n) α
noncomputable def g2.{w} (α : Type w) (n : Nat) : Nat := if h : n = 0 then 0 else g1 α (n - 1)
termination_by n
decreasing_by have : ∀ _ : Type w, True := fun _ => trivial; omega
end
/-- error: unknown universe level `w` -/
#guard_msgs in
noncomputable def g3.{w} (α : Type w) (n : Nat) : Nat := go n where
  go (n : Nat) : Nat := if h : n = 0 then 0 else go (n - 1)
  termination_by (fun (_ : Type w) => n) α
  decreasing_by have : ∀ _ : Type w, True := fun _ => trivial; omega
/-- error: unknown universe level `w` -/
#guard_msgs in
def g4.{w} (α : Type w) (n : Nat) : Nat := if h : n = 0 then 0 else g4 α (n - 1)
termination_by structural (fun (_ : Type w) => n) α
@[simp] def g5.{w} (α : Type w) (x : Option α) : Option α := x.bind fun y => some y
/-- error: unknown universe level `w`
---
error: Unknown identifier `foo` -/
#guard_msgs in
def g6.{w} (α : Type w) (x : Nat) : Option α := do
  if x = 0 then none else g6 α (x - 1)
partial_fixpoint monotonicity fun (_ : Type w) => by exact foo
instance g7.{w} (α : Type w) : Inhabited (Option α) where
  default := (none : Option (α : Type w))
/-! A name that a body made is not known in the next body or header. -/
/-- error: unknown universe level `u_1` -/
#guard_msgs in
mutual
def h1 (α : Type s) : Prop := ∃ β : Type _, Nonempty (β → α)
def h2 (α : Type s) : Prop := ∃ β : Type u_1, Nonempty (β → α)
end
theorem h3 (α : Type s) : (∃ β : Type _, Nonempty (β → α)) → True := fun _ => trivial
theorem h4 (α : Type s) : (∃ β : Type u_1, Nonempty (β → α)) → True := fun _ => trivial
axiom a1.{w} (α : Type w) : ∃ β : Type w, Nonempty (β → α)
/-- warning: Variable name `α` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _α

Note: This linter can be disabled with `set_option linter.unusedVariables false` -/
#guard_msgs in
example (α : Type w) : True := trivial
axiom a2.{t} : (α : Type t) → α → (β : Type _) → Nonempty (β → α)
instance : Inhabited (Type t) := ⟨PUnit⟩
instance : Inhabited (Type t → Type t) := ⟨id⟩
/-- error: no macro or `[quot_precheck]` instance for syntax kind `Lean.Parser.Term.type` found
  Type s
This means we cannot eagerly check your notation/quotation for unbound identifiers; you can use `set_option quotPrecheck false` to disable this check. -/
#guard_msgs in
notation "𝕋" => Type s
/-- error: elaboration function for `term𝕋` has not been implemented
  𝕋 -/
#guard_msgs in
example (α : 𝕋) : True := trivial
/-- info: a2 : ∀ (α : Type u_1) (a : α) (β : Type u_2), Nonempty (β → α) -/
#guard_msgs in
#check @a2
/-- info: h1 : Type u_1 → Prop -/
#guard_msgs in
#check @h1
/-- info: h2 : Type u_1 → Prop -/
#guard_msgs in
#check @h2
