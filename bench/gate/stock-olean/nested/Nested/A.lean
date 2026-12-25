theorem same (p : Prop) : p → p := fun x => x

axiom Tag : (∀ p : Prop, p → p) → Type

inductive Carrier (α : Type) where
  | mk : Tag same → α → Carrier α
