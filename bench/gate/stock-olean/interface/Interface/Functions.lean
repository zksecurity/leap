module

public import Interface.Data

/-! Functions whose equation theorems, matchers and splitters are made and exported here. -/

public section

namespace Interface

@[expose] def Outcome.tries : Outcome α → Nat
  | .done _ => 0
  | .failed _ => 1
  | .again next n => next.tries + n

@[expose] def classify : Nat → Nat → List Nat → Nat
  | 0, _, [] => 0
  | 0, n + 1, _ :: _ => n
  | m + 1, 0, _ => m
  | _, _, x :: _ => x
  | _, _, _ => 7

@[expose] def halve (n : Nat) : Nat :=
  if h : n < 2 then n else halve (n / 2)
termination_by n
decreasing_by omega

/-- Its proof depends on the list before it: `simp` rewrites the list with `pick.congr_simp`, whose binders are implicit too. -/
@[expose] def pick {α : Type u} [DecidableEq α] (xs : List α) (h : xs ≠ []) : α := xs.head h

theorem pick_append_nil {α : Type u} [DecidableEq α] (xs : List α) (h : xs ++ [] ≠ []) :
    pick (xs ++ []) h = pick xs (by simpa using h) := by
  simp only [List.append_nil]

theorem tries_done (x : α) : (Outcome.done x).tries = 0 := by simp [Outcome.tries]

theorem classify_zero (n : Nat) : classify 0 n [] = 0 := by simp [classify]

theorem classify_le (m n : Nat) : classify m n [] ≤ m + 7 := by
  unfold classify; split <;> simp_all <;> omega

theorem halve_small (n : Nat) (h : n < 2) : halve n = n := by rw [halve]; simp [h]

/-- Two arguments split together: unfolding it proves a goal that simplification renames and leaves the same. -/
def allPairs (p : α → β → Bool) (xs : List α) (ys : List β) : Bool :=
  match xs, ys with
  | [], _ => true
  | _, [] => true
  | x :: xs, y :: ys => p x y && allPairs p xs ys

theorem allPairs_nil (p : α → β → Bool) (ys : List β) : allPairs p [] ys = true := by
  unfold allPairs; rfl

mutual
/-- Not by structural recursion: packed into one function, whose result's type depends on the case. -/
def evens (xs : List α) (n : Nat) : List α := match n with
  | 0 => []
  | n + 1 => match xs with
    | [] => []
    | x :: xs => x :: (odds xs n).toList
termination_by n
def odds (xs : List α) (n : Nat) : Array α := match n with
  | 0 => #[]
  | n + 1 => match xs with
    | [] => #[]
    | _ :: xs => (evens xs n).toArray
termination_by n
end

inductive Machine where
  | halted
  | stuck (at_ : Nat)
  | running (at_ : Nat)

/-- The equations of the last case hold where the cases before it don't: their proofs reduce both `match`es. -/
@[expose] def run (fuel : Nat) (m : Machine) : Option Machine :=
  match m with
  | .halted | .stuck _ => some m
  | _ =>
    match fuel with
    | 0 => none
    | fuel + 1 => run fuel (if fuel = 3 then .halted else m)

theorem run_zero (n : Nat) : run 0 (.running n) = none := by simp [run]

end Interface
