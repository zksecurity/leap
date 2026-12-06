module
public import Aeneas
@[expose] public section

/-- The mathematical value of a `num-bigint` 0.4.8 unsigned integer. -/
@[rust_type "num_bigint::biguint::BigUint"]
structure num_bigint.biguint.BigUint where
  val : Nat
  deriving DecidableEq, Inhabited

@[ext] theorem num_bigint.biguint.BigUint.ext {a b : num_bigint.biguint.BigUint}
    (h : a.val = b.val) : a = b := by
  cases a
  cases b
  simp_all

/-- The two parse-error kinds of `num-bigint` 0.4.8. -/
inductive num_bigint.BigIntErrorKind where
  | Empty
  | InvalidDigit
  deriving DecidableEq, Inhabited

/-- A `num-bigint` parse error retains its error kind. -/
@[rust_type "num_bigint::ParseBigIntError"]
structure num_bigint.ParseBigIntError where
  kind : num_bigint.BigIntErrorKind
  deriving DecidableEq, Inhabited
