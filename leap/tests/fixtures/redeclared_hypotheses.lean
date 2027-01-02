/-! Tactics and terms after a step that declares hypotheses again (`refine` instantiates their types): metavariables and terms
made before name them by their first declarations. -/
set_option linter.unusedVariables false
-- `rw … at` with a metavariable whose context has the later hypotheses
theorem rw_at {f : Nat → Option Nat} {p : Nat} (hfree : ∀ x, x = p → f x = none) :
    ∀ c o, f c = some o → True → True := by
  refine fun c o ho ho' => ?_
  have hcp : c ≠ _ := fun e => by rw [e, hfree _ rfl] at ho; cases ho
  trivial
theorem rw_at_more {f : Nat → Option Nat} {p : Nat} (hfree : ∀ x, x = p → f x = none) :
    ∀ c o, f c = some o → c = c → (∃ q, q = o) → True := by
  refine fun c o ho h₁ h₂ => ?_
  have hcp : c ≠ _ := fun e => by rw [e, hfree _ rfl] at ho; exact absurd ho (by simp)
  trivial
inductive Vec (α : Type) : Nat → Type
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)
theorem cases_indices : ∀ n (v : Vec Nat n), n = n → True := by
  refine fun n v h => ?_
  cases v with
  | nil => trivial
  | cons a w => trivial
theorem induction_generalizing : ∀ n (v : Vec Nat n) m, n = m → m = n := by
  refine fun n v m h => ?_
  induction v generalizing m with
  | nil => exact h.symm
  | cons a w ih => exact h.symm
theorem induction_nat : ∀ n m : Nat, n ≤ m → m ≤ m + n := by
  refine fun n m h => ?_
  induction n generalizing m with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_add_right _ _
theorem match_term : ∀ n (v : Vec Nat n), n = n → True := by
  refine fun n v h => ?_
  exact match n, v, h with
  | _, .nil, _ => trivial
  | _, .cons _ _, _ => trivial
theorem match_dep : ∀ n (v : Vec Nat n) (w : Vec Nat n), v = w → True := by
  refine fun n v w h => ?_
  exact match v, h with
  | .nil, _ => trivial
  | .cons _ _, _ => trivial
theorem rcases_clear : ∀ p q : Prop, p ∧ q → (p → q) → q := by
  refine fun p q h k => ?_
  rcases h with ⟨-, hq⟩
  exact hq
theorem rcases_eq : ∀ a b c : Nat, a = b ∧ b = c → a = c := by
  refine fun a b c h => ?_
  obtain ⟨rfl, rfl⟩ := h
  rfl
theorem dsimp_at : ∀ a b : Nat, id a = b → id b = a → a = b := by
  refine fun a b h h' => ?_
  dsimp only [id] at h h'
  exact h
theorem clear_many : ∀ a b : Nat, a = b → b = a → True := by
  refine fun a b h h' => ?_
  clear h h' a
  trivial
theorem simp_all_at : ∀ a b : Nat, a = b → b = 0 → a = 0 := by
  refine fun a b h h' => ?_
  simp_all
theorem have_hole : ∀ a b : Nat, a = b → b = 0 → a = 0 := by
  refine fun a b h h' => ?_
  have k : a = _ := h
  rw [h'] at k
  exact k
theorem let_deps : ∀ a : Nat, a = a → ∃ f : Nat → Nat, f a = a + 1 := by
  refine fun a h => ?_
  let b := a
  refine ⟨?f, ?g⟩
  case f => exact fun x => x + 1
  rfl
/-- info: Try this:
  [apply] simp only [h, h'] -/
#guard_msgs in
theorem simp_says : ∀ a b : Nat, a = b → b = 0 → a = 0 := by
  refine fun a b h h' => ?_
  simp? [h, h']
def half : Nat → Nat → Nat
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, m => half n m + 1
termination_by n => n
theorem half_le : ∀ n m, half n m ≤ n := by
  refine fun n m => ?_
  fun_induction half n m with
  | case1 => exact Nat.le_refl _
  | case2 => exact Nat.zero_le _
  | case3 n m ih => exact Nat.succ_le_succ (Nat.le_succ_of_le ih)
theorem injection_eq : ∀ a b c : Nat, (a, b) = (b, c) → a = c := by
  refine fun a b c h => ?_
  cases h
  rfl
theorem match_rw : ∀ (n : Nat) (v : Vec Nat n) (_ : n = n), ∃ k, k = n := by
  refine fun n v h => ⟨n, ?_⟩
  exact match v with
  | .nil => rfl
  | .cons _ _ => rfl
theorem cases_in_have : ∀ n (v : Vec Nat n), n = n → True := by
  refine fun n v h => ?_
  have k : n = n + 0 := by
    cases v with
    | nil => exact h
    | cons a w => exact h
  trivial
theorem subst_changed (a : id Nat) (b : Nat) (h : a = b) : b = a := by
  change Nat at a
  subst a
  rfl
theorem subst_changed_symm (a : id Nat) (b : Nat) (h : b = a) : b = a := by
  change Nat at a
  subst a
  rfl
theorem subst_refined : ∀ (a b : id Nat) (_ : a = b), b = a := by
  refine fun a b h => ?_
  dsimp only [id] at a
  subst a
  rfl
