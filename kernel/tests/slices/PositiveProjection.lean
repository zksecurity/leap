abbrev Pred (α : Type u) := α → Prop

instance : HasSubset (Pred α) where
  Subset p q := ∀ ⦃x⦄, p x → q x

inductive Always (step : α → α → Prop) (p : Pred α) : α → Prop where
  | base {a} : p a → Always step p a
  | step {a} (h : (step a : Pred α) ⊆ Always step p) : Always step p a

inductive Reach (r : α → α → Prop) (p : Pred α) : α → Prop where
  | here {x} : p x → Reach r p x
  | next {x} (existsNext : ∃ y, r x y) (allNext : (r x : Pred α) ⊆ Reach r p) : Reach r p x

-- The induction hypothesis takes a successor and the proof of the edge to it.
theorem reach_induction {r : α → α → Prop} {p q : Pred α} (hp : p ⊆ q)
    (hs : ∀ x, (∃ y, r x y) → (∀ y, r x y → q y) → q x) {x} (h : Reach r p x) : q x :=
  Reach.rec (motive := fun x _ => q x) (fun h => hp h)
    (fun hx _ ih => hs _ hx (fun y hy => @ih y hy)) h

def pair : (Prop → Prop) × Nat := (fun p => True → p, 3)

inductive B : Prop where
  | base : B
  | step : pair.1 B → B

inductive C : Prop where
  | base : C
  | step : (⟨C, trivial⟩ : { _p : Prop // True }).1 → C

def nested : Nat × ((Prop → Prop) × Nat) := (0, pair)

inductive Nested : Prop where
  | base : Nested
  | step : nested.2.1 Nested → Nested
