import Nested.A
import Nested.Z

/-- Its recursors have `Nested.A`'s `same`, as `Carrier.mk` does; the theorem below has `Nested.Z`'s. -/
inductive Tree where
  | node : Carrier Tree → Tree

theorem Tree.same (p : Prop) : p → p := _root_.same p
