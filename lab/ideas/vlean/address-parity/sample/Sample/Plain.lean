/-! Each way a definition can end up with generated names or proofs in its body. -/
namespace Sample

inductive Tree (α : Type u) where
  | leaf
  | node (l : Tree α) (x : α) (r : Tree α)
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited, Ord

inductive Rose (α : Type u) where
  | mk (x : α) (cs : List (Rose α))

mutual
inductive Even' : Nat → Prop
  | zero : Even' 0
  | succ : Odd' n → Even' (n + 1)
inductive Odd' : Nat → Prop
  | succ : Even' n → Odd' (n + 1)
end

structure Point where
  x : Nat
  y : Nat
  h : x ≤ y
  deriving DecidableEq, Repr

class Shape (α : Type) where
  area : α → Nat
  pos : ∀ a, 0 < area a + 1

instance : Shape Point where
  area p := p.y - p.x
  pos p := by omega

/-- Structural recursion with a matcher. -/
def Tree.size : Tree α → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

/-- Well-founded recursion, whose proof is in the body. -/
def log2 (n : Nat) : Nat :=
  if h : n ≤ 1 then 0 else 1 + log2 (n / 2)
termination_by n
decreasing_by omega

def collatzLike (n fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | f + 1 => if n % 2 = 0 then collatzLike (n / 2) f else collatzLike (3 * n + 1) f

/-- Proofs inside a body, by several tactics. -/
def mid (a : Array Nat) (h : 2 < a.size) : Nat × Fin a.size :=
  (a[1]'(by omega) + a[0]'(by omega), ⟨2, by grind⟩)

def shrink (p : Point) (k : Nat) : Point :=
  { x := p.x, y := p.y + k, h := by have := p.h; simp only [Nat.le_add_right_of_le, this] }

def classify : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | n + 1, m + 1 => classify n m

def sumTo (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    if i % 3 = 0 then continue
    s := s + i
  return s

def firstBig (xs : List Nat) : Option Nat := do
  let mut last := none
  for x in xs do
    if x > 10 then
      last := some x
      break
  last

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

def viaTactic (n : Nat) : { m : Nat // n ≤ m } := by
  refine ⟨n + 1, ?_⟩
  exact Nat.le_succ n

def viaDecide : { m : Nat // m * m = 49 } := ⟨7, by decide⟩

def withCast (h : n = m) (v : Vector Nat n) : Vector Nat m := h ▸ v

private def secret (n : Nat) : Nat := n * 2 + 1
def usesPrivate (n : Nat) : Nat := secret n + 1

noncomputable def choose (h : ∃ n : Nat, n > 5) : Nat := h.choose

opaque hidden : Nat
abbrev Small := { n : Nat // n < 10 }
def lt3 (n : Nat) : Decidable (n < 3 ∧ n ≠ 1) := inferInstance

theorem size_leaf : (Tree.leaf : Tree α).size = 0 := by simp [Tree.size]
theorem mid_fst (a : Array Nat) (h : 2 < a.size) : (mid a h).1 = a[1] + a[0] := rfl
theorem log2_le (n : Nat) : log2 n ≤ n := by
  induction n using log2.induct with
  | case1 n h => rw [log2]; simp [h]
  | case2 n h ih => rw [log2]; simp only [h, dite_false]; omega
theorem classify_refl (n : Nat) : classify n n = true := by induction n <;> simp_all [classify]
theorem shrink_x (p : Point) : (shrink p k).x = p.x := rfl
end Sample
