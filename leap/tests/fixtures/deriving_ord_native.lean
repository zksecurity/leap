module
public section

/-! Native `deriving Ord` coverage against stock Lean across every branch of
`Lean.Elab.Deriving.Ord`: enum, structure, proof & dependent fields, recursive,
mutual, nested, zero-constructor, linear construction (`linear_construction_threshold`),
standalone `deriving instance`, private constructors under `@[expose]`, and non-inductive rejection. -/

inductive OrdEnum where
  | a
  | b
  | c
  deriving Ord

structure OrdRec where
  id : Nat
  name : String
  flag : Bool
  deriving Ord

inductive OrdDep : Nat → Type where
  | mk (n : Nat) (h : n = n) (x : Nat) : OrdDep n
  deriving Ord

inductive OrdPoly.{u, v} (α : Type u) (β : Type v) where
  | inl (a : α)
  | inr (b : β)
  deriving Ord

inductive OrdTree where
  | leaf (n : Nat)
  | node (l r : OrdTree)
  deriving Ord

mutual
  inductive OrdEven where
    | zero
    | succ (o : OrdOdd)
  inductive OrdOdd where
    | succ (e : OrdEven)
end

deriving instance Ord for OrdEven, OrdOdd

inductive OrdRose where
  | mk (xs : List OrdRose)
  deriving Ord

inductive OrdVoid where
  deriving Ord

section Linear
set_option deriving.ord.linear_construction_threshold 0

structure OrdLinearSingle where
  x : Nat
  h : x = x
  y : String
  deriving Ord

inductive OrdLinearMulti where
  | empty
  | one (n : Nat) (h : n = n)
  | two (a : String) (b : Bool)
  deriving Ord

inductive OrdLinearParam (α : Type) (β : Type) where
  | left (a : α)
  | right (b : β)
  | both (a : α) (b : β)
  deriving Ord

inductive OrdLinearDep : Nat → Type where
  | zero : OrdLinearDep 0
  | mk (n : Nat) (x : Nat) : OrdLinearDep n
  deriving Ord

inductive OrdLinearRec where
  | leaf (n : Nat)
  | branch (l r : OrdLinearRec)
  deriving Ord

end Linear

inductive OrdPrivCtor where
  | private mk (n : Nat)

/--
error: cannot use `deriving ... @[expose]` with `OrdPrivCtor` as it has one or more private constructors
-/
#guard_msgs in
deriving instance @[expose] Ord for OrdPrivCtor

axiom OrdNotInductive : Type

/--
error: None of the deriving handlers for class `Ord` applied to `OrdNotInductive`
-/
#guard_msgs in
deriving instance Ord for OrdNotInductive

#guard compare OrdEnum.a OrdEnum.b == Ordering.lt
#guard compare OrdEnum.c OrdEnum.b == Ordering.gt
#guard compare (OrdRec.mk 1 "a" false) (OrdRec.mk 1 "b" false) == Ordering.lt
#guard compare (OrdTree.leaf 2) (OrdTree.node (.leaf 1) (.leaf 3)) == Ordering.lt
#guard compare (OrdLinearMulti.one 1 rfl) (OrdLinearMulti.one 2 rfl) == Ordering.lt
#guard compare (OrdLinearMulti.two "a" false) (OrdLinearMulti.empty) == Ordering.gt
#guard compare (OrdPoly.inl 1 : OrdPoly Nat String) (OrdPoly.inr "a") == Ordering.lt
#guard compare (OrdLinearParam.both 1 "a") (OrdLinearParam.both 1 "b") == Ordering.lt
#guard compare (OrdLinearDep.mk 2 1) (OrdLinearDep.mk 2 3) == Ordering.lt
#guard compare (OrdLinearRec.leaf 1) (OrdLinearRec.branch (.leaf 0) (.leaf 2)) == Ordering.lt
