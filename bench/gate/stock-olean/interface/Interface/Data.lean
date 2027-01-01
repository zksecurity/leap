module

/-! Types whose generated declarations carry `grind` patterns, simp theorems with universe levels and hidden names. -/

public section

namespace Interface

structure Counter where
  count : Nat
  step : Nat

inductive Outcome (α : Type u) where
  | done (value : α)
  | failed (reason : String)
  | again (next : Outcome α) (tries : Nat)

/-- Nested in lists: the lemmas about the size of those are exported too. -/
inductive Tree (α : Type u) where
  | leaf (value : α)
  | node (children : List (Tree α))

mutual
inductive EvenLength {α : Type u} : List α → Prop where
  | nil : EvenLength []
  | cons (x : α) (rest : OddLength xs) : EvenLength (x :: xs)
inductive OddLength {α : Type u} : List α → Prop where
  | cons (x : α) (rest : EvenLength xs) : OddLength (x :: xs)
end

inductive Steps {α : Type u} [DecidableEq α] : List α → List α → Prop where
  | stop : Steps xs xs
  | drop [Inhabited α] (h : x ≠ default) (rest : Steps xs ys) : Steps (x :: xs) ys

class Sized (α : Type u) where
  size : α → Nat

instance [Sized α] : Sized (List α) where
  size xs := (xs.map Sized.size).sum

deriving instance Repr, DecidableEq for Counter

end Interface
