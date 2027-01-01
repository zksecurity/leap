import Lean
/-! The proofs of `decreasing_by` and `where … finally` are elaborations of their own: they know neither the header's universe names
nor the scope's, and the names they make start anew. -/
open Lean Elab Term Meta
universe u v
set_option linter.unusedVariables false
set_option linter.checkUnivs false
/-- A sort of a new universe parameter, as Mathlib's `Type*`. -/
elab "TypeS" : term => do levelMVarToParam (.sort (.succ (← mkFreshLevelMVar)))
def dec₁ (α : TypeS) (n : Nat) : Nat := if h : n = 0 then 0 else dec₁ α (n - 1)
termination_by n
decreasing_by
  have : ∀ γ : TypeS, Nonempty (γ → γ) := fun _ => ⟨id⟩
  omega
/-- info: @[irreducible] def dec₁.{u_1} : Type u_1 → Nat → Nat -/
#guard_msgs in
#print sig dec₁
def dec₂ (α : TypeS) (β : Type (max u v)) (n : Nat) : Nat := if h : n = 0 then 0 else dec₂ α β (n - 1)
termination_by (fun _ : TypeS => n) PUnit
decreasing_by
  have : ∀ γ : TypeS, Nonempty (γ → γ) := fun _ => ⟨id⟩
  simp_wf; omega
/-- info: @[irreducible] def dec₂.{u, v, u_1} : Type u_1 → Type (max u v) → Nat → Nat -/
#guard_msgs in
#print sig dec₂
/-- error: unknown universe level `u`
---
error: (kernel) declaration has metavariables 'dec₃'
---
error: (kernel) declaration has metavariables 'dec₃.eq_def' -/
#guard_msgs in
noncomputable def dec₃ (n : Nat) : Nat := if h : n = 0 then 0 else dec₃ (n - 1)
termination_by n
decreasing_by
  have : ∀ γ : Type u, Nonempty (γ → γ) := fun _ => ⟨id⟩
  omega
/-- error: (kernel) invalid reference to undefined universe level parameter 'u_1'
---
error: (kernel) invalid reference to undefined universe level parameter 'u_1' -/
#guard_msgs in
def dec₄ (n m : Nat) : Nat := if h : n = 0 then m else dec₄ (n - 1) (m + 1)
decreasing_by
  have : ∀ γ : TypeS, Nonempty (γ → γ) := fun _ => ⟨id⟩
  simp_wf; omega
theorem fin₁ (α : TypeS) : ∃ n : Nat, n = 0 := ⟨0, ?_⟩
where finally
  have : ∀ γ : TypeS, Nonempty (γ → γ) := fun _ => ⟨id⟩
  rfl
/-- info: theorem fin₁.{u_1} : ∀ (α : Type u_1), ∃ n, n = 0 -/
#guard_msgs in
#print sig fin₁
/-- error: unknown universe level `u` -/
#guard_msgs in
theorem fin₂ : ∃ n : Nat, n = 0 := ⟨0, ?_⟩
where finally
  have : ∀ γ : Type u, Nonempty (γ → γ) := fun _ => ⟨id⟩
  rfl
/-! Lean code can drop and replace the names (`setLevelNames`). What comes after it sees that, a branch that is taken back doesn't, and
which names are the scope's is what it was. -/
elab "ResetSort" : term => do setLevelNames []; return mkSort .one
elab "OnlyW" : term => do setLevelNames [`w]; return mkSort .one
elab "forgetTerm" : term => do setLevelNames []; return mkNatLit 0
elab "forgetLevels" : tactic => do setLevelNames []
elab "forgetThenFail" : tactic => do setLevelNames []; throwError "no"
def head₁ (x : ResetSort) := x
/-- info: def head₁ : Type → Type -/
#guard_msgs in
#print sig head₁
/-- error: unused universe parameter 'w' -/
#guard_msgs in
def head₂ (x : OnlyW) := x
/-- error: unused universe parameter 'w' -/
#guard_msgs in
theorem head₃ (x : OnlyW) : x = x := rfl
axiom head₄ (x : ResetSort) : x = x
/-- info: axiom head₄ : ∀ (x : Type), x = x -/
#guard_msgs in
#print sig head₄
axiom head₅ (x : OnlyW) : x = x
inductive head₆ (x : ResetSort) | mk
/-- info: inductive head₆ : Type → Type
number of parameters: 1
constructors:
head₆.mk : {x : Type} → head₆ x -/
#guard_msgs in
#print sig head₆
/-- error: unused universe parameter 'w' -/
#guard_msgs in
inductive head₇ (x : OnlyW) | mk
/-- error: unused universe parameter 'w' -/
#guard_msgs in
structure head₈ (x : OnlyW) where y : Nat
mutual
def head₉ (x : ResetSort) := x
def head₁₀ (x : ResetSort) := x
end
example (α : Type u) (x : α) : α := by
  first
  | exact forgetTerm
  | exact @id.{u+1} α x
example (α : Type u) (x : α) : α := by
  first
  | forgetThenFail
  | exact @id.{u+1} α x
example (α : Type u) (x : α) : α := by
  try forgetThenFail
  exact @id.{u+1} α x
/-- error: unknown universe level `u` -/
#guard_msgs in
example (α : Type u) (x : α) : α := by
  forgetLevels
  exact @id.{u+1} α x
/-- error: unknown universe level `u` -/
#guard_msgs in
example (α : Type u) (x : α) : α := by
  (forgetLevels; skip)
  exact @id.{u+1} α x
/-- error: unknown universe level `u` -/
#guard_msgs in
example (α : Type u) (x : α) : α := by
  have := forgetTerm
  exact @id.{u+1} α x
example (α : Type u) (x : α) : α := by
  first
  | (forgetLevels; fail)
  | exact @id.{u+1} α x
/-- error: unknown universe level `u` -/
#guard_msgs in
example (α : Type u) (x : α) : α :=
  have _y := forgetTerm
  @id.{u+1} α x
/-- error: unknown universe level `u` -/
#guard_msgs in
example (α : Type u) (x : α) : α × α := by
  constructor
  · forgetLevels
    exact x
  · exact @id.{u+1} α x
/-- error: unsolved goals
α : Type u
x : α
⊢ α -/
#guard_msgs in
example (α : Type u) (x : α) : α := by
  all_goals forgetLevels
  conv => skip
/-- error: unknown universe level `u` -/
#guard_msgs in
example (α : Type u) (x : α) : α := by solve_by_elim only [@id.{u+1} α x]
/-- error: unknown universe level `u` -/
#guard_msgs in
example (α : Type u) (x : α) : α := by apply_assumption only [@id.{u+1} α x]
/-- error: unknown universe level `u` -/
#guard_msgs in
example (α : Type u) (x : α) : α := by apply_rules only [@id.{u+1} α x]
/-- error: unknown universe level `u` -/
#guard_msgs in
example (α : Type u) (x : α) : α := by solve_by_elim [@id.{u+1} α x]
/-- error: Invalid simp theorem: Expected a proposition, but found
  α -/
#guard_msgs in
example (α : Type u) (x : α) (f : α → α) : f x = f x := by simp only [@id.{u+1} α x]
/-! An elaborator that declines leaves nothing behind for the next one, nor for what comes after; one that fails does. -/
syntax (name := myProbe) "myProbeTerm" : term
@[term_elab myProbe] def keepProbe : TermElab := fun _ _ => do
  unless (← getLevelNames).contains `u do throwError "lost u"
  return mkNatLit 0
@[term_elab myProbe] def declineProbe : TermElab := fun _ _ => do
  setLevelNames []
  throwUnsupportedSyntax
example : Nat := myProbeTerm
example (α : Type u) (x : α) : α := let _ := myProbeTerm; @id.{u+1} α x
@[term_elab Lean.Parser.Term.proj] def declineProj : TermElab := fun _ _ => do
  setLevelNames []
  throwUnsupportedSyntax
example (α : Type u) (x : α × Nat) : α := let _ := x.2; @id.{u+1} α x.1
elab "failProbe" : term => do setLevelNames []; throwError "no"
/-- error: no
---
error: unknown universe level `u` -/
#guard_msgs in
example (α : Type u) (x : α) : α := let _ : Nat := failProbe; @id.{u+1} α x
elab "waitProbe" : term <= t => do setLevelNames []; tryPostponeIfMVar t; return mkNatLit 0
example (α : Type u) (x : α) : α := let _y := waitProbe; @id.{u+1} α x
/-- error: unknown universe level `u` -/
#guard_msgs in
example (α : Type u) (x : α) : α := let _y := (waitProbe : Nat); @id.{u+1} α x
example (α : Type u) (x : α) : α := (fun (_ : Nat) => @id.{u+1} α x) waitProbe
