module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.ENat.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Convert

/-! Tactics whose proofs are the same as stock Lean's. -/

/-! `clear` and `revert` of what a `have` or `let` came from. -/

@[expose] public section
namespace ClearHave

theorem proof (P : Prop) (h : P) : P := by
  have h2 : P := h
  clear h
  exact h2

theorem value (n : Nat) : ∃ x : Nat, x = x := by
  have x := n
  clear n
  exact ⟨x, rfl⟩

theorem chained (P : Prop) (h : P) : P := by
  have h2 : P := h
  have h3 : P := h2
  clear h h2
  exact h3

theorem revert_proof (P : Prop) (h : P) : P := by
  have h2 : P := h
  revert h
  intro h
  exact h2

theorem revert_value (n : Nat) : ∃ x : Nat, x = x := by
  have x := n
  revert n
  intro n
  exact ⟨x, rfl⟩

theorem let_value_dependency (n : Nat) : True := by
  let x := n
  try clear n
  have hn : n = n := rfl
  trivial

theorem local_type_dependency (P : Prop) (h : P) : True := by
  try clear P
  have h2 : P := h
  trivial

theorem have_type_dependency (n : Nat) : True := by
  have h : n = n := rfl
  try clear n
  have hn : n = n := h
  trivial

theorem target_dependency (n : Nat) : n = n := by
  try clear n
  exact Eq.refl n

end ClearHave
end

/-! Congruence over instances of `DecidablePred` and `DecidableRel`. -/

@[expose] public section
namespace CongrDecidable

def predicate (keep : Nat → Prop) [DecidablePred keep] (x : Nat) : Bool := decide (keep x)

theorem predicate_eq (p q : Nat → Prop) [DecidablePred p] [DecidablePred q]
    (h : p = q) (x : Nat) : predicate p x = predicate q x := by
  simp only [h]

def relation (keep : Nat → Nat → Prop) [DecidableRel keep] (x y : Nat) : Bool := decide (keep x y)

theorem relation_eq (p q : Nat → Nat → Prop) [DecidableRel p] [DecidableRel q]
    (h : p = q) (x y : Nat) : relation p x y = relation q x y := by
  simp only [h]

def proposition (p : Prop) [Decidable p] (x : Nat) : Nat := if p then x else 0

theorem proposition_eq (p q : Prop) [Decidable p] [Decidable q]
    (h : p = q) (x : Nat) : proposition p x = proposition q x := by
  simp only [h]

end CongrDecidable
end

/-! The names of the goals that `conv => congr` makes. -/

@[expose] public section
namespace ConvTags

def value (x y : Nat) : Nat := x + y

theorem right (x y z : Nat) (h : y = z) : value x y = value x z := by
  conv => lhs; congr; case y => rw [h]

theorem index (p : Array Nat) (i j : Nat) (hi : i < p.size) (hj : j < p.size)
    (h : i = j) : p[i] = p[j] := by
  conv => lhs; congr; case i => rw [h]

theorem both (x y z w : Nat) (hx : x = z) (hy : y = w) : value x y = value z w := by
  conv =>
    lhs
    congr
    case y => rw [hy]
    case x => rw [hx]

theorem nested (x y z : Nat) (h : y = z) : value x (value y x) = value x (value z x) := by
  conv =>
    lhs
    congr
    case y =>
      congr
      case x => rw [h]

end ConvTags

end

/-! `convert` with holes, tactic blocks and instances for arguments. -/

@[expose] public section
namespace ConvertHoles

theorem rule {R : Type} [Semiring R] (x y : R) : x + y = y + x := add_comm x y

theorem explicit_holes {R : Type} [Semiring R] (x y : R) : x + y = y + x := by
  convert rule _ _

theorem tactic_argument {R : Type} [Semiring R] (x y : R) : x + y = y + x := by
  convert rule (by exact x) _

theorem class_rule {α : Type} [Inhabited α] : True := True.intro

theorem instance_goal (e : Empty) : True := by
  convert class_rule (α := Empty)
  exact ⟨e⟩

theorem recovery (P : Prop) (h : P) : P := by
  first
  | convert (show Nat from True.intro)
  | exact h

end ConvertHoles
end

/-! `induction … using` with applied, named, local and lambda eliminators. -/

@[expose] public section
namespace InductionUsing

@[elab_as_elim] def natInd (tag : Nat) {motive : Nat → Prop}
    (zero : motive 0) (succ : ∀ n, motive n → motive (n + 1)) (n : Nat) : motive n :=
  Nat.rec zero succ n

theorem applied (n : Nat) : n = n := by
  induction n using natInd 7 with
  | zero => rfl
  | succ k ih => rfl

theorem named (n : Nat) : n = n := by
  induction n using natInd (tag := 5) with
  | zero => rfl
  | succ k ih => rfl

theorem localElim
    (elim : ∀ (motive : Nat → Prop), (zero : motive 0) →
      (succ : ∀ n, motive n → motive (n + 1)) → (n : Nat) → motive n)
    (n : Nat) : n = n := by
  induction n using elim with
  | zero => rfl
  | succ k ih => rfl

theorem lambda (n : Nat) : n = n := by
  induction n using (fun (_ : Unit) => @natInd 4) () with
  | zero => rfl
  | succ k ih => rfl

theorem eta (n : Nat) : n = n := by
  induction n using (fun (motive : Nat → Prop) (zero : motive 0)
    (succ : ∀ k, motive k → motive (k + 1)) (k : Nat) => @natInd 9 motive zero succ k) with
  | zero => rfl
  | succ k ih => rfl

theorem boolCases (b : Bool) : b = b := by
  cases b using (Bool.casesOn) <;> rfl

theorem recovered (n : Nat) : n = n := by
  first
  | induction n using (missingEliminator 0)
  | exact Nat.rec rfl (fun k _ => rfl) n

end InductionUsing
end

/-! Grouped and typed patterns of `rintro`, `rcases` and `ext`. -/

@[expose] public section
namespace RIntroPatterns

theorem grouped : Nat → Nat → True := by
  rintro (n m : Nat)
  trivial

theorem allTyped : Nat → Nat → True := by
  rintro n m : Nat
  trivial

theorem nested : Nat → Bool → Nat → True := by
  rintro (n (b : Bool) m : Nat)
  trivial

theorem tuple : ∀ p : Nat × Nat, p.1 = p.1 := by
  rintro (⟨a, b⟩ : Nat × Nat)
  rfl

theorem branches : (True ∨ True) → Nat → True := by
  rintro ((h | h) : True ∨ True) (n : Nat) <;> trivial

theorem substitution : ∀ n : Nat, n = 0 → 0 ≤ n := by
  rintro (n : Nat) rfl
  exact Nat.le_refl 0

theorem dependent : ∀ n : Nat, n < 3 → True := by
  rintro (n : Nat) (_ : n < 3)
  trivial

theorem arrayBounds : ∀ j : Nat, j > 2 → j < 3 → False := by
  rintro j (_ : j > 2) (_ : j < 3)
  omega

theorem recover : Nat → True := by
  first
  | rintro (_ : Bool)
  | rintro (_ : Nat)
  trivial

theorem extTyped (f g : Nat → Nat → Nat) (h : ∀ n m, f n m = g n m) : f = g := by
  ext (n m : Nat)
  exact h n m

theorem finBounds {n i : Nat} (hi : i < n) :
    ∀ j : Fin n, j > ⟨i, hi⟩ → j.val < i + 1 → False := by
  rintro j (_ : j.val > i) (_ : j.val < i + 1)
  omega

theorem typedTupleBounds {n i : Nat} (hi : i < n) :
    (∃ j : Fin n, j > ⟨i, hi⟩ ∧ j.val < i + 1) → False := by
  rintro ⟨j, (lo : j.val > i), (hi : j.val < i + 1)⟩
  omega

theorem typedRcases {n i : Nat} (hi : i < n) (j : Fin n)
    (lo : j > ⟨i, hi⟩) (upper : j.val < i + 1) : False := by
  rcases lo with (lo : j.val > i)
  omega

end RIntroPatterns
end

/-! `subst` of `let` variables, with what depends on them. -/

@[expose] public section
namespace SubstLet

theorem target (n : Nat) : n = n := by
  let x := n
  change x = n
  subst x
  rfl

theorem dependent (n : Nat) : n = n := by
  let x := n
  have h : x = n := rfl
  subst x
  exact h

theorem chained (n : Nat) : n + 1 = n + 1 := by
  let x := n
  let y := x + 1
  have h : y = n + 1 := rfl
  subst x y
  exact h

theorem dependent_type {α : Type} (a : α) : ∃ z : α, z = a := by
  let x := a
  have y : {z : α // z = x} := ⟨x, rfl⟩
  subst x
  exact ⟨y.val, y.property⟩

theorem proposition : True := by
  let p : Prop := True
  have h : p := True.intro
  subst p
  exact h

theorem proof (n : Nat) : n = n := by
  let h : n = n := rfl
  subst h
  rfl

theorem unused (n : Nat) : n = n := by
  let x := n
  subst x
  rfl

theorem unused_dependent (n : Nat) : n = n := by
  let x := n
  let y := x + 1
  subst x
  subst y
  rfl

theorem equation (n m : Nat) (h : n = m) : m = n := by
  subst n
  rfl

theorem have_equation (n m : Nat) (h : n = m) : m = n := by
  have heq : n = m := h
  subst heq
  rfl

theorem intro_named (n : Nat) : (have x := n; x = n) := by
  intro x
  subst x
  rfl

theorem intro_anonymous (n : Nat) : (have x := n; x = n) := by
  intro
  rfl

end SubstLet
end

/-! `match` as a tactic, with several tactics and named goals in its branches. -/

@[expose] public section
namespace MatchBranches

theorem option_named (o : Option Nat) : o = none ∨ ∃ n, o = some n := by
  match h : o with
  | none => have original : o = none := h; left; rfl
  | some n => have original : o = some n := h; right; exact ⟨n, rfl⟩

theorem bool_branches (b : Bool) : b = false ∨ b = true := by
  match b with
  | false => left; rfl
  | true => right; rfl

theorem nested (a b : Bool) : a = a ∧ b = b := by
  match a with
  | false =>
    match b with
    | false => constructor <;> rfl
    | true => constructor <;> rfl
  | true => constructor <;> rfl

theorem grouped (n : Nat) (o : Option Nat) : n = n := by
  match o with
  | none | some _ => rfl

theorem open_branches (o : Option Nat) : o = o := by
  match o with
  | none => ?_
  | some n => ?_
  all_goals rfl

theorem dependent (o : Option Nat) (h : o ≠ none) : ∃ n, o = some n := by
  match heq : o with
  | none => exact False.elim (h rfl)
  | some n => exact ⟨n, rfl⟩

end MatchBranches

end

/-! `grind` in fields, whose steps ask the kernel. -/

@[expose] public section

namespace GrindField

theorem rationalHalf (x : ℚ) : x / 2 + x / 2 = x := by grind

theorem fieldHalf {K : Type*} [Field K] [CharZero K] (x : K) :
    x / 2 + x / 2 = x := by grind

theorem localLet {K : Type*} [Field K] [CharZero K] (x : K) :
    x / 2 + x / 2 = x := by
  let y := x / 2
  have h : y + y = x := by
    dsimp [y]
    grind
  exact h

theorem inverse {K : Type*} [Field K] [CharZero K] (y : K)
    (h : ((2 : K) / 3)⁻¹ = y) : y = 3 / 2 := by grind

end GrindField
end

/-! What the tactics refuse, with stock Lean's messages. -/

@[expose] public section
namespace Refused

/--
error: Type mismatch
  h2
has type
  P
but is expected to have type
  Q
-/
#guard_msgs in
theorem clear_dependency (P Q : Prop) (h : P) : Q := by
  have h2 : P := h
  clear h
  exact h2

/--
error: Type mismatch
  True.intro
has type
  True
but is expected to have type
  CongrDecidable.predicate p x = CongrDecidable.predicate q x
-/
#guard_msgs in
theorem congr_goal (p q : Nat → Prop) [DecidablePred p] [DecidablePred q]
    (h : p = q) (x : Nat) : CongrDecidable.predicate p x = CongrDecidable.predicate q x := by
  exact True.intro

/--
error: Case tag `z` not found.

Hint: Available tags:
  • `x`: z̵x̲
  • `y`: z̵y̲
-/
#guard_msgs in
theorem conv_goal (x y : Nat) : ConvTags.value x y = ConvTags.value x y := by
  conv => lhs; congr; case z => skip

example (x y : Nat) : ConvTags.value x y = ConvTags.value x y := by
  fail_if_success conv => lhs; congr; case y => tactic => exact True.intro
  rfl

/--
error: Type mismatch
  True.intro
has type
  True
but is expected to have type
  x = y + x
-/
#guard_msgs in
theorem convert_goal (x y : Nat) : x + y = x := by
  convert ConvertHoles.rule x y using 1
  exact True.intro

/--
error: unsolved goals
e : Empty
⊢ Inhabited Empty
-/
#guard_msgs in
theorem convert_instance (e : Empty) : True := by
  convert ConvertHoles.class_rule (α := Empty)

/--
error: Application type mismatch: The argument
  h
has type
  i < limit
but is expected to have type
  i < xs.size
in the application
  xs[i]
-/
#guard_msgs in
def index_proof {α : Type} (xs : Array α) (limit i : Nat) (h : i < limit) : α :=
  xs[i]'h

/--
error: Type mismatch
  h
has type
  n = n
but is expected to have type
  False
-/
#guard_msgs in
theorem subst_dependent (n : Nat) : False := by
  let x := n
  have h : x = x := rfl
  subst x
  exact h

/--
error: Type mismatch
  True.intro
has type
  True
but is expected to have type
  true = false ∨ true = true
-/
#guard_msgs in
theorem match_branch (b : Bool) : b = false ∨ b = true := by
  match b with
  | false => left; rfl
  | true => exact True.intro

/--
error: Type mismatch
  True.intro
has type
  True
but is expected to have type
  0 ∈ {x | x = 0}
---
error: (kernel) declaration has metavariables 'Refused.zeros'
-/
#guard_msgs in
def zeros : Submodule Nat Nat where
  carrier := {x | x = 0}
  add_mem' := by
    intro a b ha hb
    simp_all
  zero_mem' := by
    exact True.intro
  smul_mem' := by
    intro a b hb
    simp_all

end Refused
end
